"""Independent audit of the 76-digit adaptive five-term construction."""
from collections import Counter
from functools import cache
from fractions import Fraction as F
from pathlib import Path
from math import prod,comb
import json
from moments_audit import finite_prefix,baseline,dec
ROOT=Path(__file__).resolve().parent
def check_alphabet(b,alphabet):
    A=set(alphabet)
    assert len(A)==len(alphabet) and b%2 and A<=set(range(b))
    for x in A:
        for v in range(b):
            for c in range(b):
                if v+c and all((x+j*v+j*j*c)%b in A for j in range(1,5)):
                    raise ValueError((b,x,v,c))
def hits(m,d,unit,lo,s):
    # Coefficients c_t in P^d recovered from P (P^d)' = d P' P^d.
    a=Counter(minus*minus//unit for minus in range(-m,m+1))
    nonzero=list(sorted((j,n) for j,n in a.items() if j))
    co=[a[0]**d]
    for t in range(1,lo+s):
        z=sum(((d+1)*j-t)*n*co[t-j] for j,n in nonzero if j<=t)
        v,r=divmod(z,t*a[0])
        assert r==0 and v>=0
        co.append(v)
    return sum(co[lo:lo+s])
def main():
    params=json.loads((ROOT/'adaptive_band.json').read_text())
    odds={a['m']:a['digits'] for a in json.loads((ROOT/'odd_radius.json').read_text())}
    records=params['stages'];S=params['scale'];h=params['h']
    used={p for row in records for p in row['description'][1:]};assert len(used)==4
    for p in used:check_alphabet(p,odds[p])
    old=1+sum(3*5**j for j in range(h));mass=F()
    for i,row in enumerate(records):
        d,m,M=row['d'],row['m'],row['modulus']
        scheme,*radices=row['description']
        assert scheme=='digits' and M==prod(radices)
        N=prod(len(odds[b]) for b in radices);assert N==row['allowed']
        total=(2*m+1)**d;w=sum(2*m*(4*m+1)**j for j in range(d))
        span=old-1
        maxstep=[]
        for r in range(1,5):
            limits=[]
            if r>1:limits.append(span//(r-1))
            if r<4:limits.append(w//(4-r))
            maxstep.append(min(limits))
        gap=1+max(maxstep);start=old+gap
        assert all((r-1)*gap>span or (4-r)*gap>w for r in range(1,5))
        unit,lo,s=row['bin_width'],row['bin_start'],row['bin_count']
        if unit==0:
            assert d*(m//2)**2 < M
            X=total
        else:
            assert s>=1 and (s-1)*unit+d*(unit-1)<4*M
            X=hits(m,d,unit,lo,s)
        assert X==row['hits']
        ct=(X*N+M-1)//M
        fac=F(2*ct,2*start+w)
        assert int(fac*S)==row['mass_scaled']
        mass+=fac
        old=start+w
    clo,chi=finite_prefix(h)
    folded=sum(row['mass_scaled'] for row in records)
    assert F(folded,S)<=mass
    lower=clo+F(folded,S)
    gm=baseline()
    # Bounding remainder for baseline truncation at degree 116 with moment M_0=5.
    greedy_upper=gm+sum(F(5,d*(d+1)**117) for d in (1,2,3))
    gain=lower-greedy_upper
    receipt={'all_checked':len(records),'odd_moduli':sorted(used),'prefix_lower_40':dec(clo,40),'prefix_upper_40_plus_ulp':dec(chi+F(1,10**40),40),'total_lower_32':dec(lower,32),'gain_over_greedy_lower_32':dec(gain,32),'last_stage_upper':old}
    print(json.dumps(receipt,indent=2))
    Path(__file__).with_name('adaptive_audit.json').write_text(json.dumps(receipt,indent=2)+'\n')
if __name__=='__main__':main()
