"""Exact cardinality lower bounds for seven-term-free radial shells."""
from math import isqrt

# Each bit set in the mask is an allowed radius digit (least bit = zero).
MASKS = {3:1,5:3,7:15,9:7,11:15,13:15,15:31,17:31,19:63,21:63,
         23:101391,25:2097439,27:65599,29:33620255,31:8489135}

def verify_masks():
    for b, mask in MASKS.items():
        assert 0 < mask < 2**b and b%2
        for u in range(b):
            for v in range(b):
                if u==v==0:
                    continue
                for a in range(b):
                    assert any(not (mask >> ((a+u*t+v*t*t)%b))&1 for t in range(7))

def digits_cumulative(m, radius, cut):
    """Number of x in [0,2m] with (x-m)^2 <= radius and with parity sieve through cut."""
    if radius < 0:
        return 0
    distance = min(m,isqrt(radius))
    left,right=m-distance,m+distance
    stop=min(right,cut)
    odd=0 if stop<left else (stop+1)//2-left//2
    return right-left+1-odd

def histogram(m, step, cut):
    result=[]
    prev=0
    for j in range(m*m//step+1):
        count=digits_cumulative(m,(j+1)*step-1,cut)
        result.append(count-prev)
        prev=count
    return result
