"""Quotient checks and exact polynomial counting shared with the preceding certificate."""
from itertools import product,groupby

def high_filter_is_safe(mask):
    """Enumerate via the discrepancy and endpoint, independently of the mask search."""
    H=mask.bit_length()-1
    Q=[a for a in range(H+1) if mask>>a & 1]
    allowed=set(Q)
    for start,end in product(Q,repeat=2):
        delta=end-start
        if delta%6:continue
        for c in range(1,H//9+1):
            b=delta//6-6*c
            if b%2:continue
            assert any(start+b*t+c*t*t not in allowed for t in range(1,6))

def lower_histogram(poly, power, upper_size):
    nbytes=((sum(poly)**power*upper_size).bit_length()+7)//8
    code=int.from_bytes(b''.join(z.to_bytes(nbytes,'little') for z in poly),'little')
    size=power*(len(poly)-1)+1
    raw=(code**power).to_bytes(size*nbytes,'little')
    counts=[int.from_bytes(raw[j:j+nbytes],'little') for j in range(0,len(raw),nbytes)]
    assert sum(counts)==sum(poly)**power
    return counts

def accepted_runs(size,s,d,o,M,mask):
    def good(j):
        first=(j*s+o)//M
        last=(j*s+o+d*(s-1))//M
        return 0<=first<=last<mask.bit_length() and all(mask>>q & 1 for q in range(first,last+1))
    return [(g[0],g[-1]) for ok,it in groupby(range(size),key=good) if ok and (g:=list(it))]

