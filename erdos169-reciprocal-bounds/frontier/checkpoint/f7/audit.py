"""Independent top-coordinate harmonic bound for frozen seven-term radius rows."""
from bisect import bisect_right
from fractions import Fraction as F
from itertools import accumulate,groupby
from math import isqrt,prod
from pathlib import Path
import json,sys
from placement import place,verify_joins
HERE=Path(__file__).resolve().parent
import base
import previous as old
from digits import MASKS

def squares(n):return n*(n+1)*(2*n+1)//6

def bins(d,m,s):
    b=3*m+1+m%2;cut=2*m-(b+1)//2
    top=[];lo=[];mom=[]
    def odd_through(x):return max(0,(x+1)//2)
    for j in range(m*m//s+1):
        a=isqrt(j*s-1)+1 if j else 0;c=min(m,isqrt((j+1)*s-1))
        # Actual x belongs to the union of the (centered) left/right intervals.
        iv=[(m-c,m-a),(m+max(1,a),m+c)]
        n=2*(c-a+1)-(a==0);top.append(n)
        mom.append(2*(squares(c)-squares(a-1)))
        removed=sum(max(0,odd_through(min(y,cut))-odd_through(x-1)) for x,y in iv if x<=y)
        lo.append(n-removed)
    assert sum(top)==2*m+1 and sum(mom)==2*squares(m)
    assert sum(lo)==2*m+1-(cut+1)//2
    # Independently pack into an integer in binary-aligned base B; all coefficients < B.
    pop=sum(lo)**(d-1)
    bytes_width=(pop.bit_length()+7)//8;cap=(len(lo)-1)*(d-1)+1
    packed=int.from_bytes(b''.join(v.to_bytes(bytes_width,'big') for v in reversed(lo)),'big')**(d-1)
    big=packed.to_bytes(bytes_width*cap,'big')
    ways=list(reversed([int.from_bytes(big[i:i+bytes_width],'big') for i in range(0,len(big),bytes_width)]))
    assert sum(ways)==pop
    return top,mom,ways

def row_bound(row,lo,hi,precision,unit):
    d,m=row['d'],row['m'];rr=row['radices'];off=row['offset'];S=row['high_mask']
    M=prod(rr);alpha=F(prod(MASKS[v].bit_count() for v in rr),M)
    b=3*m+1+m%2;Q=b**(d-1);s=max(1,m*m//precision)
    top,mom,ways=bins(d,m,s)
    partial=[0,*accumulate(ways)]
    maxbin=d*(len(top)-1)
    def permit(j):
        lower=(s*j+off)//M;upper=(s*j+d*(s-1)+off)//M
        if lower<0 or upper>=S.bit_length():return False
        return all(S>>i&1 for i in range(lower,upper+1))
    runs=[]
    for good,it in groupby(range(maxbin+1),key=permit):
        if good:
            vals=list(it);runs.append((vals[0],vals[-1]))
    def cumulative(j):
        return partial[min(len(ways),max(0,j))]
    D=F(lo+hi,2);total=num=0
    for i,(n,t) in enumerate(zip(top,mom)):
        if not n:continue
        c=sum(cumulative(v-i+1)-cumulative(u-i) for u,v in runs)
        num+=n*c
        # Condition on the bins of accepted vectors, average over all lower-coordinate
        # signs, and use Jensen twice, last on the mean square of the top digit.
        den=D*D-Q*Q*F(t,n);assert den>0
        weight=(alpha*c*n*D)/den
        total+=unit*weight.numerator//weight.denominator
    card=alpha*num
    return total,-(-card.numerator//card.denominator)

def run(path,precision):
    w=json.loads(Path(path).read_text());h=w['h'];rows=place(w);unit=10**54;C=6**h;v=0
    verify_joins(w,rows)
    for row,(lo,hi) in zip(w['stages'],rows):
        H=row['high_mask'].bit_length()-1
        for curv in range(1,H+1):
            for B in range(-H-curv,H-curv+1):
                if B%2:continue
                vals=[B*i+curv*i*i for i in range(7)]
                bot=min(vals);top=max(vals)
                if top-bot>H:continue
                for left in range(H-(top-bot)+1):
                    assert any(not (row['high_mask']>>(left+x-bot))&1 for x in vals)
        mass,card=row_bound(row,lo,hi,precision,unit);v+=mass;C+=card
    N=rows[-1][-1];t1,t2=old.tails(N,C,unit);head=min(base.fixed_prefix(7,h,111,unit),base.raw_prefix(7,h,110,unit))
    total=head+F(v+min(t1,t2),unit)
    ans=dict(head=h,rows=len(rows),method='reflected lower-coordinate signs and binned top-digit second moments',precision=precision,card=C,N=N,zero=base.floor(head+F(v,unit)),total=base.floor(total))
    print(json.dumps(ans,indent=2))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run in ordinary Python with assertions enabled.')
    run(sys.argv[1] if len(sys.argv)>1 else HERE/'witness.json',int(sys.argv[2]) if len(sys.argv)>2 else 1024)
