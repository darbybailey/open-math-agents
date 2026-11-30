"""Independent finite-prefix enclosure from the published 156-block replay."""
from fractions import Fraction
from math import comb

def finite_prefix(h,tmax=113,scale=10**47):
    # U[t] = sum_z z^t where z is the base-5 complement of an admissible h-place suffix.
    u=[1]+[0]*tmax
    lo=hi=scale
    coeff=[[comb(t,i)*5**i*sum(a**(t-i) for a in range(1,5)) for i in range(t+1)] for t in range(tmax+1)]
    for k in range(h):
        B=5**k
        assert u[0]==4**k
        for d in (1,2,3):
            total=0
            denom=(d+1)*B
            # Sum u[t]/denom^(t+1), rounded at scale through integer Horner.
            for v in u:total=total*denom+v
            div=denom**(tmax+1)
            lo+=scale*total//div
            hi+=-(-scale*total//div) + -(-scale*u[0]//(B*d*(d+1)**(tmax+1)))
        u=[sum(k*m for k,m in zip(row,u)) for row in coeff]
    return Fraction(lo,scale),Fraction(hi,scale)

