"""Finite controls for the restricted Gauss lemma and localization costs."""
from cmath import exp
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, pi, sqrt
import json


def prime_factors(n):
    return [p for p in range(2, n+1) if n%p==0 and all(p%d for d in range(2,isqrt(p)+1))]


def check_orbits():
    checked=phases=cases=0
    largest=(0.,None)
    largest_gauss=(0.,None)
    for q in range(2,43):
        primes=prime_factors(q)
        chars=[exp(2j*pi*t/q) for t in range(q)]
        D=sum(1/sqrt(d) for d in range(1,q+1) if q%d==0)
        for u,v in product(range(q),repeat=2):
            if gcd(q,gcd(u,v))!=1:continue
            checked+=1
            mask={tuple(range(q))}
            for p in primes:
                if v%p==0:continue
                for bad in range(p):
                    # All classes are allowed; realized by translates and either binary parity.
                    mask.add(tuple(n for n in range(q) if n%p!=bad))
            pts=[(u*n+v*n*n)%q for n in range(q)]
            for allowed in mask:
                vals=sorted({pts[j] for j in allowed})
                gap=max([vals[0]+q-vals[-1],*[b-a for a,b in zip(vals,vals[1:])]])
                rel=gap/(sqrt(q)*D)
                if rel>largest[0]:largest=rel,[q,u,v,gap]
                cases+=1
                # Compare an actual complex restricted transform with its theoretical bound.
                for h in {1,q//2,max(1,q//3)}:
                    A=sum(chars[(h*pts[n])%q] for n in allowed)
                    ratio=abs(A)/(2*sqrt(2*q*gcd(h,q)))
                    if ratio>largest_gauss[0]:largest_gauss=ratio,[q,u,v,h]
                    assert ratio<=1+1e-9
                    phases+=1
    return dict(max_q=42,primitive_pairs=checked,masks=cases,transforms=phases,
                max_normalized_phase=largest_gauss,max_normalized_gap=largest)


def check_induction():
    # Eliminate the three-band denominator s by comparing its permitted interval on a rational grid.
    rows=[]
    for r in (Fraction(1,7),Fraction(1,6),Fraction(1,5),Fraction(249,1000),Fraction(1,4)):
        def feasible(a):
            lower=max((a-r)/(1-r),(2*a-1-r)/(1-a-r))
            return lower<=(1-a)/a
        values=[Fraction(i,10000) for i in range(6000,6801)]
        a=max(x for x in values if feasible(x))
        calc=lambda x:x*x+(1-2*r)*x-(1-r)
        assert calc(a)<=0<calc(a+Fraction(1,10000))
        rows.append([str(r),str(a),str(1+r+a)])
    return rows


if __name__=='__main__':
    print(json.dumps(dict(spectrum=check_orbits(),induction=check_induction()),indent=2))
