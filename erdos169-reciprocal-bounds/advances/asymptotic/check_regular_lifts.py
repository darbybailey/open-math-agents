"""Exhaust small moduli for the regular-image sufficient criterion."""
from math import gcd, isqrt
import json


def factors(q):
    return [p for p in range(2,q+1) if q%p==0 and all(p%d for d in range(2,isqrt(p)+1))]


def run(max_q=72):
    counts={'primitive_polynomials':0,'regular_masks':0,'sufficient_residues':0,'dyadic_masks':0}
    for q in range(2,max_q+1):
        pdiv=factors(q)
        odd=[p for p in pdiv if p>2]
        squares={p:{(t*t)%p for t in range(1,p)} for p in odd}
        for u in range(q):
            for v in range(q):
                if gcd(q,gcd(u,v))!=1:continue
                counts['primitive_polynomials']+=1
                pars=[None] if q%2 else [r for r in [0,1] if (q%4 or (u+2*v*r)%4)]
                polys=lambda x:(u*x+v*x*x)
                mod2=gcd(q,8)
                for r in pars:
                    counts['regular_masks']+=1
                    if r is not None:counts['dyadic_masks']+=1
                    vals={polys(n)%q for n in range(q) if (r is None or n%2==r)
                          and all((u+2*n*v)%p for p in odd)}
                    for y in range(q):
                        if r is not None and (y-polys(r))%mod2:continue
                        if all(v%p==0 or (u*u+4*v*y)%p in squares[p] for p in odd):
                            assert y in vals,(q,u,v,r,y)
                            counts['sufficient_residues']+=1
    return dict(max_modulus=max_q,**counts)


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
