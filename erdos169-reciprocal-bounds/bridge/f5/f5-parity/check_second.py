"""Alternate directed bound. Reflect every axis and evaluate its full second moment."""
from fractions import Fraction
from math import prod
from itertools import accumulate
from pathlib import Path
import json,sys
def block(row,alph,scale):
    d=row['d']; m=row['m']; step=row['step']
    b=3*m+1+(m%2);cut=2*m-(b+1)//2
    ds=[y-m for y in range(2*m+1) if y%2==0 or y>cut]
    hcount=m*m//step+1
    arr=[[0]*hcount for _ in range(3)]
    for v in ds:
        i=v*v//step
        arr[0][i]+=1;arr[1][i]+=v;arr[2][i]+=v*v
    assert min(arr[1])>=0
    n=d-1
    modulus=prod(row['radices']); allowed=prod(len(alph[p]) for p in row['radices'])
    selection=row['selection'];off=selection['offset'];A=set(selection['allowed'])
    # Build the union of allowed histogram indices for the full d-digit vectors.
    good=[]
    for j in range(1+d*(hcount-1)):
        hi=(j*step+d*(step-1)+off)//modulus;lo=(j*step+off)//modulus
        if all(k in A for k in range(lo,hi+1)):
            if good and j==good[-1][1]:good[-1]=(good[-1][0],j+1)
            else:good.append((j,j+1))
    # All powers have degree n in the digit polynomials and total absolute
    # weight at most (#digits)^n m². Use one common, carry-free power of two.
    bits=(len(ds)**n*m*m).bit_length()
    p=[]
    for f in arr:
        a=0
        for v in reversed(f):a=(a<<bits)+v
        p.append(a)
    p0,p1,p2=p; lower=p0**(n-2);V=n*(hcount-1)+1
    sums=[]
    for Q in (p0*p0,p1*p0,p2*p0,p1*p1):
        # Group unpacking 32 words per chunk to avoid quadratic bit shifting.
        raw=Q*lower;co=[];mask=(1<<bits)-1
        while len(co)<V:
            nn=min(32,V-len(co));word=raw&((1<<(bits*nn))-1);raw>>=bits*nn
            for j in range(nn):
                co.append(word&mask);word>>=bits
        assert raw==0
        c=[0,*accumulate(co)]
        sums.append([sum(c[max(0,min(V,hi-k))]-c[max(0,min(V,lo-k))] for lo,hi in good)
                     for k in range(hcount)])
    center2=2*row['start']+2*m*sum(b**i for i in range(d));h=b**n
    sum1=sum(2*b**i for i in range(n));sum2=sum((2*b**i)**2 for i in range(n))
    total=hits=0
    for z in range(-m,m+1):
        k=z*z//step;x=center2-2*h*z
        C,E,U,V2=[col[k] for col in sums]
        mu=E*sum1
        variance=U*sum2+V2*(sum1**2-sum2)
        total+=2*scale*allowed*(C*x*x+mu*x+variance)//(modulus*x**3)
        hits+=C
    assert hits==row['hits']
    return total
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    spec=json.loads(Path(sys.argv[1]).read_text());values=json.loads(Path(sys.argv[2]).read_text());alph={int(k):v for k,v in values.items()} if isinstance(values,dict) else {i['m']:i['digits'] for i in values}
    receipts=[block(row,alph,spec['scale']) for row in spec['stages']]
    out=dict(h=spec['h'],stages=len(receipts),scale=spec['scale'],total=sum(receipts),row_lower=receipts)
    Path(sys.argv[3]).write_text(json.dumps(out,indent=1)+'\n')
    print(sum(receipts))
