"""Upper-envelope placement from the interval supports of the preceding stages."""
from itertools import combinations_with_replacement, product

def head_intervals(h, digits=2):
    cuts = min(digits,h)
    power=5**(h-cuts)
    suffix=3*(power-1)//4
    return [(1+power*sum(v*5**i for i,v in enumerate(word)),1+power*sum(v*5**i for i,v in enumerate(word))+suffix) for word in product(range(4),repeat=cuts)]

def hulls(head, blocks, depth=4):
    if len(blocks)>depth:
        return [(1,blocks[-depth-1][1]),*blocks[-depth:]]
    return sorted(head+blocks)

def first_safe(intervals, width):
    # For r old terms, the first term a must lie in the intersection of [L_i−i*d,U_i−i*d].
    highest=0
    for r in range(1,5):
        for chain in combinations_with_replacement(intervals,r):
            least=1;greatest=width//(4-r) if r<4 else intervals[-1][1]
            for i,(lo,hi) in enumerate(chain):
                for j in range(i+1,r):
                    lo2,hi2=chain[j];dt=j-i
                    least=max(least,(lo2-hi+dt-1)//dt)
                    greatest=min(greatest,(hi2-lo)//dt)
            if least>greatest:continue
            possible=min(hi+(r-i)*greatest for i,(_,hi) in enumerate(chain))
            highest=max(highest,possible)
    return highest+1
