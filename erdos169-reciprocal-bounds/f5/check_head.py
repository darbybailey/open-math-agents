"""Direct lower bound for the reciprocal sum of the h-digit retained prefix."""
from math import comb
from pathlib import Path
import json

def prefix(h,jmax,unit):
    assert h>=1 and jmax>=0 and unit>0
    # moment[j] = sum_y (5^l-1-y)^j, y over all l-digit words 0,1,2,3.
    # At l=0 there is exactly one empty word of value zero.
    sums=[sum(a**s for a in (1,2,3,4)) for s in range(jmax+1)]
    rec=[[comb(j,i)*5**i*sums[j-i] for i in range(j+1)] for j in range(jmax+1)]
    moments=[1]+[0]*jmax; value=unit;N=1
    for l in range(h):
        # The integer one is the separate all-zero greedy word. Partition the
        # rest by its top nonzero digit in n-1 and the l lower digits.
        for b in range(1,4):
            R=(b+1)*N
            num=0
            for ct in moments:num=num*R+ct
            value += (unit*num)//(R**(jmax+1))
        if l<h-1:
            moments=[sum(a*b for a,b in zip(row,moments)) for row in rec];N*=5
    return value

def direct_small(h,jmax,unit):
    from fractions import Fraction
    from itertools import product
    vals=[1+sum(x*5**i for i,x in enumerate(xs)) for xs in product(range(4),repeat=h)]
    true=sum((Fraction(1,x) for x in vals),Fraction(0))
    approx=prefix(h,jmax,unit)
    assert 0 < unit*true-approx < 100
    return True

if __name__=='__main__':
    root=Path(__file__).resolve().parent
    assert direct_small(4,160,10**20)
    conf=json.loads((root/'adaptive_band.json').read_text())
    checked=json.loads((root/'verified.json').read_text())
    h,u=conf['h'],conf['scale']; J=128
    lo=prefix(h,J,u)
    result=dict(h=h,degree=J,unit=u,greedy_head_lower_scaled=lo,
                absolute_lower_scaled=lo+checked['added_lower_scaled'],
                gain_over_full_greedy_lower_scaled=checked['gain_lower_scaled'])
    (root/'absolute.json').write_text(json.dumps(result,indent=1)+'\n')
    print(result)
