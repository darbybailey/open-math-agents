"""Independent weighted-polynomial audit. Run with ordinary Python 3."""
import json
from math import prod,isqrt
from pathlib import Path
from fractions import Fraction as F
from itertools import accumulate
from placement import place,verify_joins
from digits import MASKS
from previous import tails
import base

ROOT=Path(__file__).resolve().parent
SCALE=10**45
UNIT=10**55

def interval_squares(n):
    return n*(n+1)*(2*n+1)//6

def alphabet(m,c,q,limit):
    last=m+abs(c-m)
    hist=[];sq=[]
    for j in range(last**2//q+1):
        a=isqrt(j*q-1)+1 if j else 0
        b=isqrt((j+1)*q-1)
        n=v=0
        for sgn in (1,-1):
            u=max(a,int(sgn<0));w=min(b,(2*m-c if sgn>0 else c))
            if u>w:continue
            size=w-u+1
            if limit>=0:
                # The excluded coordinates are those at odd absolute x=c±u.
                f=u if sgn>0 else max(u,c-limit)
                t=min(w,limit-c) if sgn>0 else w
                if t>=f:
                    first=f+int((c+f)%2==0)
                    size-=max(0,(t-first)//2+1)
            n+=size
            v+=interval_squares(w)-interval_squares(u-1)
        hist.append(n);sq.append(v)
    return hist,sq

def power_packed(poly,d,scale):
    return int.from_bytes(b''.join(v.to_bytes(scale,'big') for v in poly[::-1]),'big')**d

def coefficients(poly,n,scale):
    raw=poly.to_bytes(n*scale,'big')
    return [int.from_bytes(raw[j:j+scale],'big') for j in range(len(raw)-scale,-1,-scale)]

def row_mass(row,L,U):
    m=row['m'];d=row['d'];c=row['center'];M=prod(row['radices']);o=row['offset'];mask=row['high_mask']
    W=prod(MASKS[p].bit_count() for p in row['radices'])
    H=mask.bit_length()-1
    # Exhaust via the first differences. They bound both curvature and initial slope.
    for curve in range(1,H+1):
        for slope in range(-H-curve,H-curve+1):
            if slope%2:continue
            v=[slope*t+curve*t*t for t in range(7)];z=min(v)
            for left in range(H-(max(v)-z)+1):
                assert any(not (mask>>(left+t-z))&1 for t in v)
    q=max(1,m*m//768);b=3*m+1+m%2;Q=b**(d-1);D=F(L+U,2)
    head,top_mom=alphabet(m,m,q,-1)
    low,_=alphabet(m,c,q,2*m-(b+1)//2)
    assert sum(head)==2*m+1 and sum(top_mom)==2*interval_squares(m)
    assert sum(low)==2*m+1-(2*m-(b+1)//2+1)//2
    # The coefficient of each weighted top digit is dimensionless. Rounding down
    # at SCALE supplies an integer coefficient for a second full polynomial product.
    weighted=[]
    for n,s2 in zip(head,top_mom):
        if n==0:weighted.append(0);continue
        v=F(n*SCALE)*D**2/(D**2-Q*Q*F(s2,n))
        weighted.append(v.numerator//v.denominator)
    max_coeff=sum(low)**(d-1)*max(sum(head),sum(weighted))
    width=(max_coeff.bit_length()+7)//8
    lp=power_packed(low,d-1,width)
    n=(len(low)-1)*(d-1)+len(head)
    counts=coefficients(lp*power_packed(head,1,width),n,width)
    weights=coefficients(lp*power_packed(weighted,1,width),n,width)
    assert sum(counts)==sum(low)**(d-1)*sum(head)
    assert sum(weights)==sum(low)**(d-1)*sum(weighted)
    hits=0;weight=0
    for j,(a,z) in enumerate(zip(counts,weights)):
        first=(q*j+o)//M;last=(q*j+d*(q-1)+o)//M
        if first<0 or last>H:continue
        pattern=((1<<(last-first+1))-1)<<first
        if pattern&mask==pattern:hits+=a;weight+=z
    mass=F(weight*W,M*SCALE)/D
    return UNIT*mass.numerator//mass.denominator,-(-(W*hits)//M)

def run():
    if not __debug__:raise SystemExit('Enable assertions.')
    w=json.loads((ROOT/'witness.json').read_text());h=w['h'];rows=place(w)
    verify_joins(w,rows)
    C=6**h;mass=0
    for r,(L,U) in zip(w['stages'],rows):
        z,c=row_mass(r,L,U);C+=c;mass+=z
    N=rows[-1][1];t1,t2=tails(N,C,UNIT)
    head=min(base.raw_prefix(7,h,110,UNIT),base.fixed_prefix(7,h,121,UNIT))
    val=head+F(mass+min(t1,t2),UNIT)
    ref=json.loads((ROOT/'result.json').read_text())
    assert C==ref['cardinality_floor'] and N==ref['support'] and val>F(ref['common_floor'])
    return dict(cardinality_floor=C,support=N,weighted_polynomial_floor=base.floor(val),common_floor=ref['common_floor'])
if __name__=='__main__':
    r=run()
    receipt=ROOT/'audit_result.json'
    if receipt.exists():assert r==json.loads(receipt.read_text())
    print(json.dumps(r,indent=2))
