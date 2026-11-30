"""Directed, exact finite lower estimates for f(7), with a separated product tail."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import comb
import json
import base
ROOT=Path(__file__).resolve().parent

def row_one(d,m,r,L,w,unit):
    # Evaluate the centered uniform leading-digit moments by telescoping powers.
    b=3*m+1+(m%2);Q=b**(d-1);cut=2*m-(b+1)//2;a=(cut+1)//2
    T=2*m+1-a;mu=F(m*a-a*a,T)
    X=F(2*L+w,2)-mu*((Q-1)//(b-1))
    assert X>m*Q
    V=F(4,7)**r*(2*m+1)*T**(d-1)
    powers=[m]
    for j in range(1,33):
        numerator=(m+1)**(j+1)-1-sum(comb(j+1,i)*powers[i] for i in range(j))
        q,remainder=divmod(numerator,j+1);assert remainder==0;powers.append(q)
    # Fixed point per moment avoids constructing a common rational denominator.
    total=0
    for j in range(0,33,2):
        val=(F(2*powers[j],2*m+1) if j else F(1))*(Q/X)**j*V/X
        total+=unit*val.numerator//val.denominator
    return total,-(-V.numerator//V.denominator)

def row_two(d,m,r,L,w,unit):
    # Count positive lower coordinates and use separate top-digit buckets.
    b=3*m+1
    if b%2==0:b+=1
    cut=2*m-(b+1)//2
    removed=(cut+1)//2
    T=(2*m-cut)+(cut//2+1)
    sum_kept=removed*(m-removed)
    lower_place_sum=sum(b**i for i in range(d-1))
    X=(F(2*L+w,2)*T-sum_kept*lower_place_sum)/T
    Q=b**(d-1)
    uniform_weight=F((4**r)*T**(d-1),7**r)
    cardinal=uniform_weight*(2*m+1)
    # In each subinterval the deviations of its digits from their midpoint
    # are symmetric. Retain moments 0,2,4,6 from that local expansion.
    width=max(1,(2*m+1+95)//96);total=0
    for lo in range(-m,m+1,width):
        hi=min(lo+width-1,m);n=hi-lo+1;middle=F(lo+hi,2)
        den=X-Q*middle; assert den>Q*F(n-1,2)
        n2=n*n
        v2=F(n2-1,12);v4=F((n2-1)*(3*n2-7),240)
        v6=F((n2-1)*(3*n2*n2-18*n2+31),1344)
        # Check these finite identities directly on small bucket sizes.
        if n<=8:
            for j,v in ((2,v2),(4,v4),(6,v6)):
                assert v==sum((F(i)-F(n-1,2))**j for i in range(n))/n
        ratio=(Q/den)**2
        bound=n*uniform_weight/den*(1+ratio*(v2+ratio*(v4+ratio*v6)))
        total+=unit*bound.numerator//bound.denominator
    return total,-(-cardinal.numerator//cardinal.denominator)

def tails(N,C,unit):
    depth=64
    def first(k=4):
        total=count=0
        for n in range(1,depth+1):
            t=min(k,n);F7=7**(n-t);count_frac=6**(n-t)
            for leading in product(range(6),repeat=t):
                if leading[0]==0:continue
                top=0
                for a in leading:top=7*top+a
                den=12*N*top*F7+5*N*(F7-1)+3*(N+1)
                total+=6*C*unit*count_frac//den;count+=count_frac
        assert count==6**depth-1
        return total
    def independent(k=5):
        prefix=[0]
        for _ in range(k):prefix=[7*u+i for u in prefix for i in range(6)]
        count=len(prefix)-1;value=sum(2*C*unit//(4*N*j+N+1) for j in prefix if j)
        max_suffix=0;place=1;copies=1;higher=[z for z in prefix if z>=7**(k-1)]
        for _ in range(depth-k):
            place*=7;copies*=6;max_suffix=7*max_suffix+5
            for u in higher:
                # Complementary suffixes have sum max_suffix. Average the pair.
                sum_indices=2*place*u+max_suffix
                value+=2*C*unit*copies//(2*N*sum_indices+N+1)
                count+=copies
        assert count==6**depth-1
        return value
    return first(),independent()

def small_control():
    # One tiny row permits all actual stage sets and all seven shifts to be built.
    d,m,r,b,L=3,4,1,13,1000
    w=2*m*(1+b+b*b)
    allowed=[x for x in range(2*m+1) if x>2*m-(b+1)//2 or x%2==0]
    shifts=[F(0) for _ in range(7)]
    expected=F(0);kept=[0]*7
    for x,y,z in product(allowed,allowed,range(2*m+1)):
        point=L+w-x-b*y-b*b*z
        radius=sum((u-m)**2 for u in (x,y,z));mass=F(1,point)
        expected+=F(4,7)*mass
        for shift in range(7):
            if (radius-shift)%7<4:
                shifts[shift]+=mass;kept[shift]+=1
    assert sum(shifts)/7==expected and max(shifts)>=expected
    unit=10**35
    for method in (row_one,row_two):
        mass,card=method(d,m,r,L,w,unit)
        assert F(mass,unit)<=expected and card<=max(kept)
    for n in range(1,19):
        n2=n*n
        v=[F(n2-1,12),F((n2-1)*(3*n2-7),240),
           F((n2-1)*(3*n2*n2-18*n2+31),1344)]
        for j,val in zip((2,4,6),v):
            assert sum((F(i)-F(n-1,2))**j for i in range(n))/n==val
    return len(allowed)**2*(2*m+1)

def main():
    if not __debug__:raise RuntimeError('Run under ordinary Python with assertions enabled.')
    spec=json.loads((ROOT/'witness.json').read_text());h=spec['h'];unit=10**55
    assert spec.get('p',7)==7 and spec.get('radius_digits',[0,1,2,3])==[0,1,2,3]
    control_size=small_control()
    initial=base.run(spec)
    E=1+5*(7**h-1)//6;mass1=mass2=0;Csum=6**h
    for row in spec['stages']:
        d,m,r=row['d'],row['m'],row['r']
        b=3*m+1+(m%2);w=2*m*(b**d-1)//(b-1)
        L=E+1+max(min(([((E-1)//(t-1))] if t>=2 else [])+([w//(6-t)] if t<=5 else [])) for t in range(1,7))
        u,c=row_one(d,m,r,L,w,unit);v,k=row_two(d,m,r,L,w,unit)
        assert c==k;mass1+=u;mass2+=v;Csum+=c;E=L+w
    tail1,tail2=tails(E,Csum,unit)
    one=base.raw_prefix(7,h,110,unit)+F(mass1,unit)
    two=base.fixed_prefix(7,h,121,unit)+F(mass2,unit)
    g1=one+F(tail1,unit);g2=two+F(tail2,unit);lower=min(g1,g2)
    _,greedy_upper=base.full(7,119)
    assert lower>F(initial['common_floor_32'])
    assert lower>F(base.floor(lower)) and lower-greedy_upper>F(base.floor(lower-greedy_upper))
    result=dict(k=7,small_control_digit_vectors=control_size,head_digits=h,stages=len(spec['stages']),outer_digits=64,
      nonzero_fibers=6**64-1,fiber_cardinality_floor=Csum,fiber_upper_support=E,
      original_construction_floor_32=initial['common_floor_32'],
      zero_fiber_method_A_floor_32=base.floor(one),zero_fiber_method_B_floor_32=base.floor(two),
      tail_method_A_floor_32=base.floor(F(tail1,unit)),tail_method_B_floor_32=base.floor(F(tail2,unit)),
      method_A_floor_32=base.floor(g1),method_B_floor_32=base.floor(g2),
      common_floor_32=base.floor(lower),improvement_over_full_greedy_32=base.floor(lower-greedy_upper))
    if (ROOT/'result.json').exists():assert result==json.loads((ROOT/'result.json').read_text())
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
