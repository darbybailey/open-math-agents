"""Leading digit histogram with independent coordinate signs for the short radix sieve."""
from math import isqrt

def histogram(m, width):
    B=3*m+1+(m%2)
    cutoff=2*m-(B+1)//2
    counts=[0]*(m*m//width+1)
    least=[m+1]*len(counts)
    for digit in range(2*m+1):
        if digit<=cutoff and digit%2:continue
        z=abs(digit-m)
        b=z*z//width
        counts[b]+=1;least[b]=min(least[b],z)
    return B,counts,least
