"""Verify the short-stride tail using the free-leading-digit certificate."""
from fractions import Fraction
from itertools import product
from math import prod
import json
from pathlib import Path
import sys

def compute(root, union_hits=None):
    old = json.loads((root / "result.json").read_text())
    data = root / "f5-parity"
    witness = json.loads((data / "witness.json").read_text())
    alph = json.loads((data / "alphabets.json").read_text())
    row = witness["stages"][-1]
    m,d = row["m"], row["d"]
    B = 3*m+1+(m%2)
    w = 2*m*(B**d-1)//(B-1)
    M = prod(row["radices"])
    size = prod(len(alph[str(q)]) for q in row["radices"])
    hits = row["hits"] if union_hits is None else max(union_hits,row["hits"])
    count = (hits*size+M-1)//M
    N = row["start"]+w
    assert N == old["support_upper"]
    T = 2*w+1
    a = (N+1-w)//2
    # At least 3 zero-fiber terms
    assert 2*(T+a) > 3*N-1
    # 2 zero-fiber terms followed by 3 in a single positive fiber or in different ones
    assert 2*(T+a-N)>w and 2*T-w>2*(N-1)
    # With 1 zero-fiber term, extrapolated offset is in [a-w/3, a+4w/3].
    assert 3*(T+a)-w>3*N and 3*(-T+a)+4*w<3
    # One orientation of the whole translated row give at least the reciprocal at its midpoint per site.
    unit = 10**65
    keep,depth = 5,128
    slow=fast=groups=0
    for length in range(1,depth+1):
        k=min(keep,length)
        r=length-k
        Q=5**r
        for digits in product(range(4), repeat=k):
            if not digits[0]:continue
            j=0
            for digit in digits:j=5*j+digit
            # Average or largest low suffix, respectively
            slow+=4*unit*count*4**r//(T*(4*j*Q+3*(Q-1))+4*a+2*w)
            fast+=8*unit*count*4**r//(T*(8*j*Q+3*(Q-1))+8*a+4*w)
            groups+=1
    assert fast>=slow and groups>0
    return {"spacing":T,"offset":a,"width":w,"cardinality_floor":count,
            "groups":groups,"outer_digits":depth,"scale":unit,
            "tail_endpoint_scaled":slow,"tail_jensen_scaled":fast}

if __name__ == "__main__":
    print(json.dumps(compute(Path(sys.argv[1])),indent=2))


def check_small():
    """Directly enumerate possible progressions in a finite model of the joins."""
    N,w=30,20
    a=(N+1-w)//2
    T=2*w+1
    zero={1,3,6,10,15,21,28}
    seed={0,1,3,6,10,15,20}
    points=set(zero)
    indices=[0]
    for _ in range(3):
        indices=[5*j+k for j in indices for k in range(4)]
    for j in indices[1:]:
        direct={T*j+a+x for x in seed}
        reflected={T*j+a+w-x for x in seed}
        weight=lambda b: sum(Fraction(1,x) for x in b)
        chosen=max((direct,reflected),key=weight)
        assert weight(chosen)>=Fraction(2*len(seed),2*(T*j+a)+w)
        points.update(chosen)
    ordered=sorted(points)
    for i,x in enumerate(ordered):
        for y in ordered[i+1:]:
            d=y-x
            if x+4*d>ordered[-1]:break
            assert any(x+t*d not in points for t in (2,3,4))
    return {'indices':len(indices),'points':len(points)}
