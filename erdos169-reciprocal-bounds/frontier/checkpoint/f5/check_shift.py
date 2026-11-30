"""Exhaustive check of the shift identity and its signed rounding on small boxes."""
from fractions import Fraction
from itertools import product
from math import prod
from residue_shift import gain, histograms


def check():
    checked=0
    all_shifts=0
    for m,d,step in [(3,3,2),(4,4,3),(5,3,3),(6,4,4)]:
        radices=[9,5];alphas={'9':[0,3,6,7], '5':[0,2]}
        allowed={a+9*b for a in alphas['9'] for b in alphas['5']}
        M=prod(radices); B=3*m+1+m%2
        low=[y-m for y in range(2*m+1) if y%2==0 or y>2*m-(B+1)//2]
        start=B**d; lower_hist=histograms(low,d-1,step,m)
        direct=[[0]*(len(lower_hist[0])-1) for _ in range(3)]
        for zs in product(low,repeat=d-1):
            direct[sum(z*z for z in zs)%3][sum(z*z//step for z in zs)]+=1
        assert all(v==b-a for dd,hh in zip(direct,lower_hist) for v,a,b in zip(dd,hh,hh[1:]))
        for off in (0,7,14):
            qs=[0,1,3]; row={'m':m,'d':d,'step':step,'radices':radices,'start':start,'selection':{'kind':'quotient','allowed':qs,'offset':off}}
            by_res=[Fraction() for _ in range(M)];hits=0
            for v in product(*([low]*(d-1)),range(-m,m+1)):
                bin_idx=sum(z*z//step for z in v)
                lo=bin_idx*step+off;hi=lo+d*(step-1)
                if any(t not in qs for t in range(lo//M,hi//M+1)):continue
                val=Fraction(1,start+sum((m-z)*B**i for i,z in enumerate(v)))
                s=sum(z*z for z in v)
                by_res[s%M]+=val;hits+=1
            row['hits']=hits
            exact=[sum(by_res[(x+t)%M] for x in allowed) for t in range(M)]
            mean=sum(exact)/M
            inc=[sum(exact[t::3])/(M//3)-mean for t in range(3)]
            scale=10**40;floor=gain(row,alphas,scale)
            assert all(Fraction(a,scale)<=b for a,b in zip(floor,inc))
            assert sum(inc)==0 and mean==sum(by_res)*len(allowed)/M
            checked+=1;all_shifts+=len(exact)
    return {'small_boxes':checked,'explicit_shifts':all_shifts}

if __name__=='__main__':print(check())
