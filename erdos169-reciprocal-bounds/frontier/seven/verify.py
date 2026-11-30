"""Two directed evaluations for shifted-center, seven-term-free blocks."""
from pathlib import Path
from fractions import Fraction
from math import isqrt,prod
from itertools import accumulate,product
import json
import base
from digits import MASKS,verify_masks
from placement import place,verify_joins
from previous import tails
from sieve import high_filter_is_safe,lower_histogram,accepted_runs
ROOT=Path(__file__).resolve().parent
UNIT=10**55
PRECISION=768

def square_sum(z):
    return z*(z+1)*(2*z+1)//6

def separate_bins(m,center,cut,step):
    """Count signed coordinate intervals and, for the top digit, its square sum."""
    extent=max(center,2*m-center)
    counts=[];moments=[]
    for i in range(extent**2//step+1):
        lo=isqrt(i*step-1)+1 if i else 0
        hi=isqrt((i+1)*step-1)
        total=moment=0
        for a,b in ((center-hi,center-lo),(center+max(1,lo),center+hi)):
            a=max(0,a);b=min(2*m,b)
            if a>b:continue
            last=min(cut,b)
            holes=max(0,(last+1)//2-a//2)
            total+=b-a+1-holes
            if cut==-1:
                # Sum (x-center)^2, by the polynomial identity valid at all integers.
                moment+=square_sum(b-center)-square_sum(a-1-center)
        counts.append(total);moments.append(moment)
    return counts,moments

def cumulative_bins(m,center,cut,step):
    counts=[];prior=0;extent=max(center,2*m-center)
    for i in range(extent**2//step+1):
        dist=isqrt((i+1)*step-1)
        a=max(0,center-dist);b=min(2*m,center+dist)
        last=min(b,cut)
        holes=0 if last<a else (last+1)//2-a//2
        val=b-a+1-holes
        counts.append(val-prior);prior=val
    return counts

def stage(row,L,U,precision=PRECISION):
    d,m=row['d'],row['m'];o,S=row['offset'],row['high_mask'];c=row['center'];bases=row['radices']
    assert d>=2 and m>=1 and 0<=c<=2*m and S>0 and all(x in MASKS for x in bases)
    high_filter_is_safe(S)
    M=prod(bases);W=prod(MASKS[x].bit_count() for x in bases)
    b=3*m+1+m%2;Q=b**(d-1);s=max(1,m*m//precision);cut=2*m-(b+1)//2
    lower,_=separate_bins(m,c,cut,s); top,z2=separate_bins(m,m,-1,s)
    assert lower==cumulative_bins(m,c,cut,s) and top==cumulative_bins(m,m,-1,s)
    assert sum(top)==2*m+1 and sum(z2)==2*square_sum(m)
    assert sum(lower)==2*m+1-max(0,(cut+1)//2)
    counts=lower_histogram(lower,d-1,sum(top));ps=[0,*accumulate(counts)]
    runs=accepted_runs(len(counts)+len(top)-1,s,d,o,M,S)
    center2=L+U;card=first=second=0
    for i,t in enumerate(top):
        if not t:continue
        n=0
        for start,finish in runs:
            aa=max(0,start-i);bb=min(len(counts),finish-i+1)
            if aa<bb:n+=ps[bb]-ps[aa]
        card+=n*t
        den=center2**2-4*Q**2*i*s
        assert den>0
        first+=UNIT*W*n*t*2*center2//(M*den)
        den_t=center2**2*t-4*Q**2*z2[i]
        assert den_t>0
        second+=UNIT*W*n*t*t*2*center2//(M*den_t)
    assert second>=first
    return first,second,-(-(card*W)//M)

def direct_control():
    checked=0
    for d,m,c,o,high,L in [(3,3,1,-2,511,2),(3,4,6,2,31,80),(3,4,3,-1,127,13),(2,5,6,-6,511,70)]:
        b=3*m+1+m%2;w=2*m*(b**d-1)//(b-1);U=L+w;M=7
        row=dict(d=d,m=m,center=c,offset=o,radices=[7],high_mask=high)
        lower=[x for x in range(2*m+1) if x%2==0 or x>2*m-(b+1)//2]
        C=[0]*M;mass=Fraction();encoded=[set() for _ in range(M)]
        for vec in product(*([lower]*(d-1)),range(2*m+1)):
            r=sum((x-c)**2 for x in vec[:-1])+(vec[-1]-m)**2
            h=(r+o)//M
            if h<0 or not (high>>h)&1:continue
            y=sum(x*b**i for i,x in enumerate(vec[:-1]));z=vec[-1]*b**(d-1)
            y2=2*m*((b**(d-1)-1)//(b-1))-y
            for shift in range(M):
                if MASKS[7]>>((r-shift)%7)&1:
                    C[shift]+=1;encoded[shift].add(L+z+y)
                    mass+=Fraction(1,L+z+y)+Fraction(1,L+z+y2)
        for A in encoded:
            for x in A:
                for t in A:
                    if t>x:assert any(x+j*(t-x) not in A for j in range(2,7))
        a,b,k=stage(row,L,U,24)
        assert 0<=a<=b and Fraction(b,UNIT)<=mass/(2*M) and k<=max(C)
        checked+=1
    return checked

def run():
    if not __debug__:raise SystemExit('Enable ordinary Python assertions.')
    w=json.loads((ROOT/'witness.json').read_text());h=w['h']
    verify_masks();control=direct_control();rows=place(w);verify_joins(w,rows)
    N=rows[-1][1];C=6**h;A=B=0
    for par,(L,U) in zip(w['stages'],rows):
        a,b,c=stage(par,L,U);A+=a;B+=b;C+=c
    u,v=tails(N,C,UNIT)
    h1=base.raw_prefix(7,h,110,UNIT);h2=base.fixed_prefix(7,h,121,UNIT)
    mass_a=h1+Fraction(A+u,UNIT);mass_b=h2+Fraction(B+v,UNIT);lower=min(mass_a,mass_b)
    prior=Fraction('13.49762075067676105049629143317827')
    assert lower>prior and lower>Fraction(base.floor(lower))
    return dict(k=7,head_digits=h,stages=len(rows),shifted_center_rows=sum(x['center']!=x['m'] for x in w['stages']),small_controls=control,precision=PRECISION,support=N,cardinality_floor=C,method_A=base.floor(mass_a),method_B=base.floor(mass_b),common_floor=base.floor(lower),gain_over_previous=base.floor(lower-prior))
if __name__=='__main__':
    result=run()
    receipt=ROOT/'result.json'
    if receipt.exists():assert result==json.loads(receipt.read_text())
    print(json.dumps(result,indent=2))
