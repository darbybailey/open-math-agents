"""Independently bound the full seven-term construction using directed top-bin weights."""
import argparse
from fractions import Fraction
import hashlib
from itertools import accumulate, groupby
import json
from math import prod
from pathlib import Path
import sys

UNIT = 10**55
WEIGHT_SCALE = 10**45
PACKAGE = Path(__file__).resolve().parent

def directed_floor(x):
    n = x.numerator*10**32 // x.denominator
    return f'{n // 10**32}.{n % 10**32:032d}'

def high_is_safe(mask):
    height = mask.bit_length()-1
    for curvature in range(1, height//9+1):
        # Span of endpoints is |6s+36c| <= height.
        for slope in range(-(height//6)-6*curvature, height//6-6*curvature+1):
            if slope % 2:
                continue
            trace = [slope*t + curvature*t*t for t in range(7)]
            origin = min(trace)
            admissible_starts = mask
            for value in trace:
                admissible_starts &= mask >> (value-origin)
            assert not admissible_starts, 'admissible quadratic trace'

def bins(r,lo,hi,precision,alphabet,power_bytes):
    m,d,c = r['m'],r['d'],r['center']
    b = 3*m+1+(m%2)
    Q = b**(d-1)
    assert 0<=c<=2*m and hi-lo==2*m*(b**d-1)//(b-1)
    step = max(1,m*m//precision)
    lower,_ = alphabet(m,c,step,2*m-(b+1)//2)
    top,squares = alphabet(m,m,step,-1)
    n = (len(lower)-1)*(d-1)+1
    total = sum(lower)**(d-1)
    word = max(1,(total.bit_length()+7)//8)
    raw = power_bytes(b''.join(x.to_bytes(word,'little') for x in lower),d-1,n*word)
    prefix = [0,*accumulate(int.from_bytes(raw[k:k+word],'little') for k in range(0,len(raw),word))]
    assert prefix[-1]==total and sum(top)==2*m+1
    assert sum(squares)==m*(m+1)*(2*m+1)//3
    twice_mid = lo+hi
    weights = []
    for count,s2 in zip(top,squares):
        if not count:
            weights.append(0)
            continue
        den = twice_mid**2*count - 4*Q**2*s2
        assert den>0
        # Per-bin weight is count * E[D/(D+Qz)] for paired signs,
        # bounded from below by substituting E[z^2] in the convex kernel.
        weights.append(WEIGHT_SCALE*twice_mid**2*count**2//den)
    return step,prefix,top,weights,twice_mid

def evaluate(r, prepared, digit_masks):
    step,prefix,top,weights,twice_mid = prepared
    mask = r['high_mask']
    assert mask>0 and r['radices']
    high_is_safe(mask)
    mod = prod(r['radices'])
    mult = prod(digit_masks[b].bit_count() for b in r['radices'])
    allowed = [q for q in range(mask.bit_length()) if (mask>>q)&1]
    offset = r['offset']
    intervals = []
    for _,group in groupby(enumerate(allowed),key=lambda z:z[1]-z[0]):
        qq = [v for _,v in group]
        lower = -((offset-qq[0]*mod)//step)
        upper = (mod*(qq[-1]+1)-1-offset-r['d']*(step-1))//step
        if upper>=lower:
            intervals.append((lower,upper+1))
    cardinality = weighted = 0
    n = len(prefix)-1
    for j,(count,weight) in enumerate(zip(top,weights)):
        if not count:
            continue
        copies = sum(prefix[min(n,max(0,right-j))] - prefix[min(n,max(0,left-j))]
                     for left,right in intervals)
        cardinality += copies*count
        weighted += copies*weight
    return (UNIT*weighted*mult*2//(WEIGHT_SCALE*mod*twice_mid),
            (cardinality*mult+mod-1)//mod)

def run(checkpoint,inputs):
    if not __debug__:
        raise SystemExit('Run with ordinary Python assertions enabled.')
    for line in (inputs/'checkpoint.sha256').read_text().splitlines():
        expected,rel=line.split('  ',1)
        assert hashlib.sha256((checkpoint/rel).read_bytes()).hexdigest()==expected
    sys.path.insert(0,str(checkpoint/'seven'))
    sys.path.insert(1,str(checkpoint/'checkpoint'/'f5'))
    from audit import alphabet
    from base import fixed_prefix,raw_prefix
    from digits import MASKS,verify_masks
    from placement import place,verify_joins
    from previous import tails
    from refined_radius import power_bytes
    verify_masks()
    w=json.loads((checkpoint/'seven'/'witness.json').read_text())
    rows=place(w)
    verify_joins(w,rows)
    alt={i:(rad,o,s) for i,rad,o,s in json.loads((inputs/'alternate_masks.json').read_text())}
    shapes=dict(json.loads((inputs/'alternate_shapes.json').read_text()))
    selected=json.loads((inputs/'row_comparisons.json').read_text())
    assert len(selected)==len(rows)
    card=6**w['h']
    mass=0
    for i,(r,(lo,hi)) in enumerate(zip(w['stages'],rows)):
        coarse=bins(r,lo,hi,768,alphabet,power_bytes)
        _,n=evaluate(r,coarse,MASKS)
        card+=n
        choice=selected[i]
        assert choice['row_index']==i and choice['selected_A']>choice['old_A']
        candidate=r
        end=hi
        if choice['source']=='mask':
            rad,o,s=alt[i]
            candidate=dict(r,radices=rad,offset=o,high_mask=s)
        elif choice['source']=='shape':
            candidate=shapes[i]
            m,d=candidate['m'],candidate['d']
            b=3*m+1+(m%2)
            end=lo+2*m*(b**d-1)//(b-1)
            assert end<=hi
        else:
            assert choice['source']=='refined'
        fine=bins(candidate,lo,end,3072,alphabet,power_bytes)
        weight,_=evaluate(candidate,fine,MASKS)
        assert weight>=choice['selected_A']
        mass+=weight
    support=rows[-1][1]
    reference=json.loads((checkpoint/'seven'/'result.json').read_text())
    assert card==reference['cardinality_floor'] and support==reference['support']
    head=min(raw_prefix(7,w['h'],110,UNIT),fixed_prefix(7,w['h'],121,UNIT))
    tail=min(tails(support,card,UNIT))
    total=head+Fraction(mass+tail,UNIT)
    primary=json.loads((inputs/'masks_result.json').read_text())
    assert total>Fraction(primary['strict_floor'])
    return {'stages':len(rows),'cardinality_floor':card,'support':support,
            'weighted_floor':directed_floor(total),'certified_common_floor':primary['strict_floor']}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkpoint',type=Path)
    parser.add_argument('--inputs',type=Path,default=PACKAGE)
    args=parser.parse_args()
    result=run(args.checkpoint.resolve(),args.inputs.resolve())
    receipt=args.inputs/'audit_result.json'
    if receipt.exists():
        assert result==json.loads(receipt.read_text())
    print(json.dumps(result,indent=2))
