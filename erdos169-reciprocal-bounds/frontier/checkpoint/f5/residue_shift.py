"""Certified improvement from conditioning mixed-radix shift on its residue modulo three."""
import json
from itertools import accumulate
from math import prod
from pathlib import Path
import sys


def multiply(a, b):
    return [sum(a[i]*b[(r-i)%3] for i in range(3)) for r in range(3)]


def histograms(axis, n, step, m):
    # Encode the binned radius in the places of an integer. Even intermediate
    # nonnegative coefficients are bounded by the total number of n-tuples.
    size=m*m//step+1
    word=(len(axis)**n).bit_length()//8+1
    raw=[[0]*size for _ in range(3)]
    for z in axis:
        raw[z*z%3][z*z//step]+=1
    powers=[int.from_bytes(b''.join(x.to_bytes(word,'little') for x in v),'little') for v in raw]
    rem=n
    out=[1,0,0]
    while rem:
        if rem%2: out=multiply(out,powers)
        rem//=2
        if rem: powers=multiply(powers,powers)
    h=[]
    for a in out:
        bb=a.to_bytes(word*(n*(size-1)+1),'little')
        h.append([0,*accumulate(int.from_bytes(bb[i:i+word],'little') for i in range(0,len(bb),word))])
    assert sum(x[-1] for x in h)==len(axis)**n
    return h


def gain(row, alphas, scale):
    q=3; mods=row['radices']; s0=alphas[str(mods[0])]; assert mods[0]%q==0
    multiplicities=[sum(d%q==r for d in s0) for r in range(q)]
    if len(set(multiplicities))==1:return [0,0,0]
    m=row['m'];d=row['d'];n=d-1;step=row['step'];B=3*m+1+m%2;M=prod(mods);rest=prod(len(alphas[str(k)]) for k in mods[1:])
    T=[v-m for v in range(2*m+1) if v%2==0 or v>2*m-(B+1)//2]
    h=histograms(T,n,step,m);total=len(h[0])-1
    sel=row['selection']; assert sel['kind']=='quotient'; good=set(sel['allowed']); o=sel['offset']
    runs=[]
    for j in range(d*(m*m//step)+1):
        l=(j*step+o)//M; u=(j*step+d*(step-1)+o)//M
        if all(k in good for k in range(l,u+1)):
            if runs and runs[-1][1]==j:runs[-1][1]+=1
            else:runs.append([j,j+1])
    top=B**n; rad=m*(top-1)//(B-1); summed=0;del_low=[0,0,0]
    for z in range(-m,m+1):
        b=z*z//step; r=z*z%3; center=row['start']+(m-z)*top+rad
        for lowr,g in enumerate(h):
            ct=sum(g[max(0,min(total,hi-b))]-g[max(0,min(total,lo-b))] for lo,hi in runs)
            summed+=ct
            for t in range(q):
                c=q*multiplicities[(r+lowr-t)%q]-len(s0)
                # Lower-bound a signed weighted harmonic contribution by the
                # unfavorable endpoint. Python integer division rounds down.
                den=center+rad if c>=0 else center-rad
                del_low[t]+=scale*ct*c*rest//(M*den)
    assert summed==row['hits']
    return del_low


def main():
    if not __debug__: raise RuntimeError('Use ordinary Python with assertions enabled.')
    specpath=Path(sys.argv[1]); count=int(sys.argv[2]); spec=json.loads((specpath/'witness.json').read_text()); a=json.loads((specpath/'alphabets.json').read_text()); scale=10**60
    rows=[]
    for r in spec['stages'][:count]:
        if r['selection']['kind']=='quotient': ds=gain(r,a,scale)
        else: ds=[0,0,0]
        rows.append(ds);print(len(rows),max(0,*ds)/scale,flush=True,file=sys.stderr)
    print(json.dumps({'scale':scale,'examined':count,'method':'low shift mod 3; independent signed mass deltas against uniform shift','baseline_increment_scaled':sum(max(0,*ds) for ds in rows),'row_deltas_scaled':rows},indent=2))

if __name__=='__main__':main()
