"""Finite independent tests of the two geometric implications. Python stdlib."""
from collections import Counter
from itertools import combinations, product
from math import gcd
from fractions import Fraction
from pathlib import Path
import json


def localize(k,m,R):
    stats=Counter()
    if not 2<=R<k<=m:return stats
    for step in range(1,m):
        if m//gcd(m,step)<k:continue
        paths=[[(x+j*step)%m for j in range(k)] for x in range(m)]
        good=[ap for ap in paths if all(y*R<(R-2)*m for y in ap)]
        if not good:continue
        cand=[]
        for q in range(1,R+1):
            rr=(q*step)//m
            for a in (rr,rr+1):
                e=q*step-a*m
                if gcd(a,q)==1 and abs(e)*R<=m:cand.append((q,e))
        if not cand:raise ValueError(('no approximant',k,m,R,step))
        for prog in good:
            for q,e in cand:
                if e==0:raise ValueError('zero increment at long order')
                if not all(prog[j+q]-prog[j]==e for j in range(k-q)):raise ValueError('wrap')
                if q==1:
                    stats['q=1']+=1;continue
                ap=prog if e<0 else prog[::-1]
                j=min(range(q),key=ap.__getitem__)
                if q*ap[j]>3*m:raise ValueError(('start',ap,j))
                sub=ap[j::q]
                if len(sub)<(k//q) or not all(0<=x and x*q<=3*m for x in sub):raise ValueError(('localized',ap,j))
                if not all(a-b==abs(e) for a,b in zip(sub,sub[1:])):raise ValueError('increment')
                stats['q>1']+=1
                stats['q>1, genuinely nonaffine']+=int(len(set(b-a for a,b in zip(ap,ap[1:])))>1)
    return stats


def finite_witnesses():
    out=[]
    for k,b,R in ((5,19,4),(7,31,6),(11,47,8),(13,71,10),(17,101,12),(23,137,16),(31,223,20),(41,401,24)):
        # Tiny finite version: after the seam remove point blockers for all
        # localized q-spaced subvectors. Compare against all complete modular
        # progressions from scratch, without relying on the approximation.
        seam={i for i in range(b) if i*R>=(R-2)*b}
        forbidden=set();full=0
        for step in range(1,b):
            for x in range(b):
                ap=[(x+j*step)%b for j in range(k)]
                if any(y in seam for y in ap):continue
                if len(set(y-x for x,y in zip(ap,ap[1:])))==1:continue
                full+=1
                qq=[]
                for q in range(1,R+1):
                    z0=(q*step)//b
                    for a in (z0,z0+1):
                        e=q*step-a*b
                        if gcd(a,q)==1 and abs(e)*R<=b:qq.append((q,e))
                q,e=min(qq)
                if q==1:raise ValueError('nonaffine wrong')
                ap=ap if e<0 else ap[::-1]
                j=min(range(q),key=ap.__getitem__)
                seq=ap[j::q]
                if not all(y*q<=3*b for y in seq):raise ValueError('nonlocal')
                forbidden.add(frozenset(seq))
        nsets=len(forbidden)
        extra=set()
        while forbidden:
            freq=Counter(x for h in forbidden for x in h)
            pivot=max(freq,key=lambda x:(freq[x],-x));extra.add(pivot)
            forbidden={h for h in forbidden if pivot not in h}
        keep=set(range(b))-seam-extra
        for x in keep:
            for y in keep-{x}:
                d=(y-x)%b
                p=[(x+j*d)%b for j in range(k)]
                if all(t in keep for t in p) and len(set(s-t for t,s in zip(p,p[1:])))!=1:raise ValueError('replay')
        out.append(dict(k=k,b=b,R=R,nonaffine_after_seam_signed=full,
                        distinct_local_cores=nsets,retained=len(keep),
                        deleted=sorted(seam|extra)))
    return out


def quadratic():
    out=[]
    for p in (3,5,7,11):
        imgs={frozenset((a+b*j+c*j*j)%p for j in range(p))
              for a,b,c in product(range(p),repeat=3) if b or c}
        hit=next(z for a in range(1,p+1) for z in combinations(range(p),a)
                 if all(set(z)&v for v in imgs))
        m=p*p
        allowed={x for x in range(m) if x%p not in hit and x//p not in hit}
        tested=0
        for a in sorted(allowed):
            for l,c in product(range(m),repeat=2):
                if not (l or c):continue
                tested+=1
                if all((a+j*l+j*j*c)%m in allowed for j in range(p)):raise ValueError(('polynomial',p,a,l,c))
        out.append(dict(prime=p,modulus=m,excluded_digits=hit,images=len(imgs),allowed=len(allowed),tested=tested))
    return out

def main():
    counts=Counter()
    for k,m,R in product((5,7,11,15,23),(16,21,25,31,35,48,71,97),(3,4,5,6,8,10)):
        counts.update(localize(k,m,R))
    data=dict(localization_cases=dict(counts),tested_unwrapping_sets=finite_witnesses(),quadratic_sieves=quadratic())
    (Path(__file__).with_name('layer_audit.json')).write_text(json.dumps(data,indent=2)+'\n')
    print(dict(counts),[(r['k'],r['b'],r['retained']) for r in data['tested_unwrapping_sets']], [(r['prime'],r['tested']) for r in data['quadratic_sieves']])
if __name__=='__main__':main()
