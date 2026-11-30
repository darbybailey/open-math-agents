"""Pure integer/rational verification for a prime-length reciprocal-sum witness."""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import json

def raw_prefix(p,h,J,unit):
    # M_j(l)=sum of z^j over l-digit complementary suffixes, digits 1,...,p-1.
    powers=[sum(a**t for a in range(1,p)) for t in range(J+1)]
    coeff=[[comb(t,i)*p**i*powers[t-i] for i in range(t+1)] for t in range(J+1)]
    moments=[1]+[0]*J;base=1;total=unit
    for l in range(h):
        for b in range(1,p-1):
            den=(b+1)*base;acc=0
            for x in moments:acc=acc*den+x
            total+=unit*acc//den**len(moments)
        if l+1<h:moments=[sum(c*x for c,x in zip(row,moments)) for row in coeff]
        base*=p
    return F(total,unit)

def fixed_prefix(p,h,J,unit):
    # Lower endpoints for E[(z/p^l)^j] for a uniform l-digit suffix.
    X=[unit]+[0]*J;factor=F(1);total=unit
    sums=[sum(a**t for a in range(1,p)) for t in range(J+1)]
    div=[(p-1)*p**t for t in range(J+1)]
    coeff=[[comb(t,i)*sums[t-i] for i in range(t+1)] for t in range(J+1)]
    for l in range(h):
        for b in range(1,p-1):
            q=b+1;v=0
            for x in reversed(X):v=(v+x)//q
            term=factor*v;total+=term.numerator//term.denominator
        X=[sum(c*x for c,x in zip(row,X))//den for row,den in zip(coeff,div)]
        factor*=F(p-1,p)
    return F(total,unit)

def full(p,J):
    powers=[sum(a**t for a in range(1,p)) for t in range(J+1)]
    E=[F(p)]
    for j in range(1,J+1):
        E.append(sum(comb(j,i)*z*powers[j-i] for i,z in enumerate(E))/(p**(j+1)-(p-1)))
    low=1+sum(z/(b+1)**(j+1) for b in range(1,p-1) for j,z in enumerate(E))
    return low,low+sum(F(p,b*(b+1)**(J+1)) for b in range(1,p-1))

def floor(x,q=32):
    z=x.numerator*10**q//x.denominator
    return f'{z//10**q}.{z%10**q:0{q}d}'

def run(spec):
    p=spec.get('p',7);D=spec.get('radius_digits',[0,1,2,3]);D=set(D)
    h=spec['h'];unit=10**53;sg=0;sg2=F(0)
    assert p>=5 and all(p%v for v in range(2,p)) and D<=set(range(p))
    for a,b,c in product(range(p),repeat=3):
        if (b or c):assert any((a+b*t+c*t*t)%p not in D for t in range(p))
    for x,y,z in product(D,repeat=3):
        if x==y==z:continue
        seq=[x,y,z];curv=(z-2*y+x)%p
        for _ in range(p-3):seq.append((2*seq[-1]-seq[-2]+curv)%p)
        assert any(u not in D for u in seq)
    E=1+(p-2)*(p**h-1)//(p-1)
    assert E==1+sum((p-2)*p**l for l in range(h))
    for row in spec['stages']:
        d,m,r=row['d'],row['m'],row['r']
        assert min(d,m,r)>=1
        M=p**r;A=len(D)**r;radix=3*m+1+m%2
        w=2*m*(radix**d-1)//(radix-1)
        threshold=2*m-(radix+1)//2
        T=2*m+1-max(0,(threshold+1)//2)
        assert d*m*m<((p-1)//2)**2*M and radix%2 and radix>3*m
        C=-(-(T**(d-1)*(2*m+1)*A)//M)
        caps=[]
        for t in range(1,p):
            v=[]
            if t>=2:v.append((E-1)//(t-1))
            if t<=p-2:v.append(w//(p-t-1))
            caps.append(min(v))
        L=1+E+max(caps)
        sg+=2*C*unit//(2*L+w)
        # Independent range and cardinality and no-bridge check.
        b=3*m+1
        while b%2==0:b+=1
        assert w==sum(2*m*b**i for i in range(d))
        cutoff=max(0,2*m-(b+1)//2)
        other=(cutoff//2+1)+(2*m-cutoff)
        avg=F((2*m+1)*other**(d-1))*F(len(D),p)**r
        card=(avg.numerator+avg.denominator-1)//avg.denominator
        assert card==C
        for oldlen in range(1,p):
            iv=[(1,E)]*oldlen+[(L,L+w)]*(p-oldlen)
            lo=1;hi=L+w
            for j,(lj,uj) in enumerate(iv):
                for i in range(j):
                    li,ui=iv[i]
                    lo=max(lo,-((ui-lj)//(j-i)));hi=min(hi,(uj-li)//(j-i))
            assert lo>hi
        sg2+=F(card,L+F(w,2))
        E=L+w
    one=raw_prefix(p,h,111,unit)+F(sg,unit)
    two=fixed_prefix(p,h,121,unit)+sg2
    fmin=min(one,two)
    gl,gu=full(p,119)
    assert fmin>gu and fmin>F(floor(fmin))
    assert fmin-gu>F(floor(fmin-gu))
    return dict(k=p,head_digits=h,stages=len(spec['stages']),
                primary_floor_32=floor(one),independent_floor_32=floor(two),
                common_floor_32=floor(fmin),gain_over_full_greedy_floor_32=floor(fmin-gu),
                full_greedy_floor_32=floor(gl),full_greedy_upper_32=floor(gu+F(1,10**32)))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Use standard Python with assertions enabled.')
    root=Path(__file__).resolve().parent
    result=run(json.loads((root/'witness.json').read_text()))
    if (root/'result.json').exists():assert result==json.loads((root/'result.json').read_text())
    print(json.dumps(result,indent=2))
