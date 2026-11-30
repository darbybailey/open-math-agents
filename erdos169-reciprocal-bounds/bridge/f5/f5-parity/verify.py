"""Verify the finite F5 construction with explicit integer and rational arithmetic."""
import json
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path

from check_head import prefix
from gaps import head_intervals, hulls, first_safe
from moments_audit import baseline, dec
from parity import histogram
from quadratic import coefficients, intervals, harmonic

ROOT=Path(__file__).resolve().parent

def verify_residues(radix, digits):
    assert radix >= 3 and radix%2==1 and len(digits)==len(set(digits))
    assert all(isinstance(v,int) and 0<=v<radix for v in digits)
    D=set(digits)
    for a,b,c in product(digits, repeat=3):
        if a==b==c:continue
        f=(a-3*b+3*c)%radix
        assert f not in D or (b-3*c+3*f)%radix not in D

def verify_high_mask(allowed):
    A=set(allowed)
    assert len(A)==len(allowed) and min(A)>=0
    for a,b,c in product(A,repeat=3):
        curvature=c-2*b+a
        if curvature<=0 or curvature%2: continue
        slope=(b-a)-curvature//2
        if slope%2:continue
        f=a-3*b+3*c
        assert f not in A or b-3*c+3*f not in A

def run():
    data=json.loads((ROOT/'witness.json').read_text())
    alphabet={int(k):v for k,v in json.loads((ROOT/'alphabets.json').read_text()).items()}
    for radix,digits in alphabet.items():verify_residues(radix,digits)
    scale,h=data['scale'],data['h']
    assert isinstance(h,int) and h>=2 and scale>0
    old=[];head=head_intervals(h);total=0
    for row in data['stages']:
        d,m,rs,step=row['d'],row['m'],row['radices'],row['step']
        assert isinstance(d,int) and d>=2 and m>=1 and step>=1 and rs
        M=prod(rs); num=prod(len(alphabet[r]) for r in rs)
        B,counts,radii=histogram(m,step)
        assert B%2 and 3*m<B and B<=4*m+1
        width=2*m*(B**d-1)//(B-1)
        support=hulls(head,old)
        start=first_safe(support,width)
        assert row['start']==start and start>max(u for l,u in support)
        old.append((start,start+width))
        specification=row['selection']
        assert specification['kind']=='quotient'
        A=specification['allowed'];off=specification['offset']
        assert 0<=off<M
        verify_high_mask(A)
        mask=sum(1<<v for v in A)
        bands=intervals(1+d*(len(counts)-1),mask,M,off,step,d)
        lower=coefficients(counts,d-1)
        top_counts=[0]*len(counts);radii=[m+1]*len(counts)
        for z in range(-m,m+1):
            j=z*z//step;top_counts[j]+=1;radii[j]=min(radii[j],abs(z))
        n,mass=harmonic(top_counts,radii,lower,bands,d,m,start,width,num,M,scale,B)
        assert n==row['hits'] and mass==row['mass_scaled']
        total+=mass
    assert total==data['added_lower_scaled']
    head_lo=prefix(h,128,scale)
    full_lower=Fraction(head_lo+total,scale)
    greedy_hi=baseline()+sum(Fraction(5,i*(i+1)**117) for i in (1,2,3))
    result={'stages':len(old),'h':h,'absolute_floor_32':dec(full_lower,32),
            'gain_over_greedy_floor_32':dec(full_lower-greedy_hi,32),
            'gain_over_previous_displayed_floor_32':dec(full_lower-Fraction('7.87230515201912672763396140683380'),32),
            'added_block_floor_32':dec(Fraction(total,scale),32)}
    assert full_lower>Fraction(result['absolute_floor_32'])
    print(json.dumps(result,indent=2))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O.')
    run()
