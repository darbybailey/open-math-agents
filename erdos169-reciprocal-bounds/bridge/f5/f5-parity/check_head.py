"""Direct lower bound for the reciprocal sum of the h-digit retained prefix."""
from math import comb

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

