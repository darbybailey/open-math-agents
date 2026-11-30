"""Exact prefix and infinite-greedy reciprocal bounds for the independent audit."""
from fractions import Fraction as F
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
    return F(lo,scale),F(hi,scale)

def baseline():
    K=116
    p=[sum((4-a)**k for a in range(4)) for k in range(K+1)]
    moments=[]
    for j in range(K+1):
        rhs=5 if j==0 else sum(comb(j,i)*p[j-i]*moments[i] for i in range(j))
        moments.append(F(rhs,5**(j+1)-4))
    return 1+sum(m/(d+1)**(j+1) for d in (1,2,3) for j,m in enumerate(moments))

def dec(x,places):
    n=x.numerator*10**places//x.denominator
    return f'{n//10**places}.{n%10**places:0{places}d}'
