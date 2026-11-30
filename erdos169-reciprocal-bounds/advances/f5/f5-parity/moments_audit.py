"""Exact prefix and infinite-greedy reciprocal bounds for the independent audit."""
from fractions import Fraction as F
from math import comb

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
