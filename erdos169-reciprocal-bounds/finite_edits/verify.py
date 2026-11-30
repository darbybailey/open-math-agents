"""Replay the finite modification lower bound using Python integers and fractions."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, gcd
from pathlib import Path
import json

BASE = Path(__file__).resolve().parent
M = 3379

@cache
def greedy(x):
    if x < 0: return False
    while x:
        x, a = divmod(x, 5)
        if a == 4: return False
    return True

def high_differences():
    m = 5**6
    # An arriving carry for i*d+x is between zero and i. Over-approximate independently.
    tails = {}
    for z in range(m):
        possibilities=[]
        for i in range(1,5):
            options=set()
            for c in range(i+1):
                h,r=divmod(M+i*z+c,m)
                if greedy(r): options.add(h)
            possibilities.append(options)
        for carries in product(*possibilities):
            tails.setdefault(carries,[]).append(z)
    assert set(tails)=={(0,0,0,0),(1,2,3,4)}
    for c in tails:
        nexts=[]
        for d in range(5):
            if all((u+i*d)%5!=4 for i,u in enumerate(c,1)):
                nc=tuple((u+i*d)//5 for i,u in enumerate(c,1))
                nexts.append((d,nc))
        assert nexts==[(0 if c[0]==0 else 4,c)]
    bound=max(tails[0,0,0,0])+1
    assert bound==2083
    return bound

def verify_cover():
    chosen=set(json.loads((BASE/'cover.json').read_text()))
    assert all(v>0 and greedy(v) for v in chosen)
    max_forward=high_differences()
    count=0
    for j in range(5):
        # The floor configurations change only at t with denominator <=4.
        # At t=u/24 all intercept breakpoints have denominator dividing 24.
        pats={tuple((a+2*(i-j)*t)//48 for i in range(5)) for t in range(24) for a in range(48)}
        assert len(pats)==14
        max_b=max_forward-1 if j==0 else (M+1)//j
        for b in range(max_b+1):
            for pat in pats:
                vals=tuple(M+(i-j)*b+pa for i,pa in enumerate(pat) if i!=j)
                if all(map(greedy,vals)):
                    assert any(v in chosen for v in vals)
                    count+=1
    assert all(not greedy(v) or v in chosen for v in range(M-4,M+5))
    return sum((F(1,v) for v in chosen),F()),len(chosen),count

@cache
def shell(n,T,J,r):
    counts=[0]*J;counts[0]=1
    for _ in range(T):
        new=[0]*J
        for v in range(n):
            k=v*v%J
            for i,x in enumerate(counts):
                z=i+k
                new[z-J if z>=J else z]+=x
        counts=new
    return counts[r]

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

def main():
    assert __debug__
    cost,num_cover,num_patterns=verify_cover()
    previous=0;gain=F();patches=[]
    for v in json.loads((BASE/'parameters.json').read_text()):
        h,D,m,T,b,n,J,r,c=(v[k] for k in ('h','D','m','T','b','n','J','res','second_count'))
        H=5**h
        assert H>previous and (M+1)*H>previous
        previous=(M+1)*H
        assert D>=1 and T>=1 and m>=2 and n>=2 and (2*m-1)**D<=2*H-1
        assert b>4*(n-1) and b%2 and b**T>D*((m-1)//4)**2
        assert J>T*((n-1)//2)**2 and gcd(6,J)==1
        assert shell(n,T,J,r)==c
        size=-(-(m**D*c)//(b**T))
        delta=F(size,(M+1)*H)-cost*F(4,5)**h
        assert delta>0
        gain+=delta;patches.append({'h':h,'gain_lower_floor':dec(delta,32)})
    lower=baseline()
    assert gain>F(3357,10**17)
    receipt=dict(cover_size=num_cover,covered_projected_patterns=num_patterns,
                 number_of_patches=len(patches),greedy_floor=dec(lower,32),
                 gain_floor=dec(gain,36),result_floor=dec(gain+lower,32),patches=patches)
    print(json.dumps(receipt,indent=2))
    (BASE/'results.json').write_text(json.dumps(receipt,indent=2)+'\n')
if __name__=='__main__':main()
