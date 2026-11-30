"""Exact harmonic and cardinality bounds for the attached finite seven-term witness."""
import json
from fractions import Fraction
from itertools import accumulate, groupby, product
from math import prod
from pathlib import Path

import base
from digits import MASKS,histogram,verify_masks
from placement import place,verify_joins
from previous import tails

ROOT=Path(__file__).resolve().parent
UNIT=10**55
PRECISION=1024

def high_filter_is_safe(mask):
    """Enumerate via the discrepancy and endpoint, independently of the mask search."""
    H=mask.bit_length()-1
    Q=[a for a in range(H+1) if mask>>a & 1]
    allowed=set(Q)
    for start,end in product(Q,repeat=2):
        delta=end-start
        if delta%6:continue
        for c in range(1,H//9+1):
            b=delta//6-6*c
            if b%2:continue
            assert any(start+b*t+c*t*t not in allowed for t in range(1,6))

def lower_histogram(poly, power, upper_size):
    nbytes=((sum(poly)**power*upper_size).bit_length()+7)//8
    code=int.from_bytes(b''.join(z.to_bytes(nbytes,'little') for z in poly),'little')
    size=power*(len(poly)-1)+1
    raw=(code**power).to_bytes(size*nbytes,'little')
    counts=[int.from_bytes(raw[j:j+nbytes],'little') for j in range(0,len(raw),nbytes)]
    assert sum(counts)==sum(poly)**power
    return counts

def accepted_runs(size,s,d,o,M,mask):
    def good(j):
        first=(j*s+o)//M
        last=(j*s+o+d*(s-1))//M
        return 0<=first<=last<mask.bit_length() and all(mask>>q & 1 for q in range(first,last+1))
    return [(g[0],g[-1]) for ok,it in groupby(range(size),key=good) if ok and (g:=list(it))]

def stage(row,L,U,precision):
    d=row['d'];m=row['m'];o=row['offset'];S=row['high_mask'];bases=row['radices']
    assert d>=2 and m>=1 and S>0 and all(x in MASKS for x in bases)
    high_filter_is_safe(S)
    M=prod(bases);W=prod(MASKS[x].bit_count() for x in bases)
    b=3*m+1+(m%2);Q=b**(d-1);s=max(1,m*m//precision);cut=2*m-(b+1)//2
    low=histogram(m,s,cut);top=histogram(m,s,-1)
    assert sum(low)==2*m+1-max(0,(cut+1)//2) and sum(top)==2*m+1
    counts=lower_histogram(low,d-1,sum(top))
    ps=[0,*accumulate(counts)]
    runs=accepted_runs(len(counts)+len(top)-1,s,d,o,M,S)
    card=mass=0;center2=L+U
    for i,t in enumerate(top):
        n=0
        for start,finish in runs:
            a=max(0,start-i);z=min(len(counts),finish-i+1)
            if a<z:n+=ps[z]-ps[a]
        n*=t
        card+=n
        den=center2**2-4*Q**2*i*s
        assert den>0
        mass+=UNIT*W*n*2*center2//(M*den)
    return mass,-(-(card*W)//M)

def small_control():
    """Direct comparison with the true mass averaged over orientations and all shifts."""
    for d,m,radices,o,S,L in [(3,3,[7],0,511,23),(3,4,[5],2,31,100),(2,5,[7],-6,511,70)]:
        b=3*m+1+m%2;w=2*m*(b**d-1)//(b-1);U=L+w;M=prod(radices);sieve=MASKS[radices[0]]
        row=dict(d=d,m=m,offset=o,radices=radices,high_mask=S)
        lower=[x for x in range(2*m+1) if x%2==0 or x>2*m-(b+1)//2]
        true_card=[0]*M;mass=Fraction()
        encoded=[set() for _ in range(M)]
        for digits in product(*([lower]*(d-1)),range(2*m+1)):
            r=sum((x-m)**2 for x in digits);q=(r+o)//M
            if q<0 or not (S>>q)&1:continue
            u=sum(x*b**i for i,x in enumerate(digits[:-1]))
            top=digits[-1]*b**(d-1)
            u2=2*m*((b**(d-1)-1)//(b-1))-u
            for shift in range(M):
                if sieve>>((r-shift)%M)&1:
                    true_card[shift]+=1;encoded[shift].add(L+top+u)
                    mass+=Fraction(1, L+top+u)+Fraction(1,L+top+u2)
        for v in encoded:
            for a in v:
                for t in v:
                    if t>a:assert any(a+j*(t-a) not in v for j in range(2,7))
        z,c=stage(row,L,U,24)
        assert Fraction(z,UNIT)<=mass/(2*M) and c<=max(true_card)

def main():
    if not __debug__:raise RuntimeError('Use normal Python with assertions enabled.')
    data=json.loads((ROOT/'witness.json').read_text())
    verify_masks();small_control()
    bounds=place(data);verify_joins(data,bounds)
    h=data['h']; card=6**h; num=0
    for row,(L,U) in zip(data['stages'],bounds):
        weight,c=stage(row,L,U,PRECISION)
        assert weight>0 and c>0
        card+=c;num+=weight
    N=bounds[-1][1]
    tail_a,tail_b=tails(N,card,UNIT)
    head_a=base.raw_prefix(7,h,110,UNIT);head_b=base.fixed_prefix(7,h,121,UNIT)
    lower=min(head_a+Fraction(tail_a,UNIT),head_b+Fraction(tail_b,UNIT))+Fraction(num,UNIT)
    old=Fraction('13.49761344113912418802728920803509')
    assert lower>old and lower>Fraction(base.floor(lower))
    return dict(k=7,head_digits=h,stages=len(bounds),outer_depth=64,precision=PRECISION,
                supported_through=N,cardinality_floor=card,head_floor=base.floor(min(head_a,head_b)),
                stage_mass_floor=base.floor(Fraction(num,UNIT)),
                outer_tail_floor=base.floor(Fraction(min(tail_a,tail_b),UNIT)),common_floor=base.floor(lower),
                gain_over_previous_floor=base.floor(lower-old))

if __name__=='__main__':
    receipt=main()
    if (ROOT/'result.json').exists():assert receipt==json.loads((ROOT/'result.json').read_text())
    print(json.dumps(receipt,indent=2))
