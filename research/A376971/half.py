"""Integer supersolution for the positive chamber, breadth first tree bound."""
from math import prod
from hashlib import sha256
from itertools import product
# Axis steps -x,+x,+z,-z,+y,-y as changes to y-x and z-y.
D=[(1,0),(-1,0),(0,1),(0,-1),(-1,1),(1,-1)]
S=10**8
N=3
T=879

def child_classes(i,j,d,p):
    for e,(u,v) in enumerate(D):
        if e in (d,p) or i+u < 0 or j+v < 0: continue
        yield [(min(x+u,N),min(y+v,N),e^1,d)
                for x in range(i,i+1+(i==N))
                for y in range(j,j+1+(j==N))]

def main():
    states=list((i,j,d,p) for i,j,d,p in product(range(N+1),range(N+1),range(6),range(6)) if p!=d^1)
    children={k:list(child_classes(*k)) for k in states}
    costs={k:24 if k[0]*k[1] else (12 if k[0]+k[1] else 4) for k in states}
    a=dict.fromkeys(states,0)
    def rhs(k):
        return (S*T**costs[k]*prod(S+max(a[e] for e in g)for g in children[k]),
                 1000**costs[k]*S**len(children[k]))
    for n in range(1,500):
        b={}
        for k in states:
            num,den=rhs(k)
            b[k]=(num+den-1)//den
        if b==a: break
        a=b
    for k in states:
        num,den=rhs(k)
        if a[k]*den<num or a[k]>2*S: raise ValueError(k)
    if not 37*T**3>25*1000**3:raise ValueError('separation')
    print('PASS',len(states),'states,',n,'rounds, max scaled value',max(a.values()))
    print('sha256 of ordered numerators',sha256(str(list(a.values())).encode()).hexdigest())
    with open('half.tsv','w') as f:
        for k in states: print(*k,a[k],sep='\t',file=f)
if __name__=='__main__':main()
