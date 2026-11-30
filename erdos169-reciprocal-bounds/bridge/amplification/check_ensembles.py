"""Exact controls on binary signature colors, grid paths and random-corner counts."""
from itertools import combinations, permutations, product
from collections import Counter
from math import comb

def line_edges(bits, copies, k):
    size = 2**bits * copies
    def varies(points):
        return all(len({x // copies >> bit & 1 for x in points})==2 for bit in range(bits))
    return [sum(1<<x for x in pts) for pts in combinations(range(size),k) if varies(pts)]

def colorings(bits,copies,k):
    size=2**bits*copies
    # Grow assignments one site at a time, checking edges when their last site arrives.
    by_last=[[] for _ in range(size)]
    for edge in line_edges(bits,copies,k):
        by_last[edge.bit_length()-1].append(edge)
    old=[0]
    for x in range(size):
        new=[]
        for a in old:
            for b in (a,a | (1<<x)):
                if all((b&e) not in (0,e) for e in by_last[x]):
                    new.append(b)
        old=new
    expected={sum(((x//copies>>j & 1)^flip)<<x for x in range(size))
              for j in range(bits) for flip in (0,1)}
    assert set(old)==expected
    return len(old)

def square_control():
    k,n,m=3,4,2
    atoms=[tuple([v]*k) for v in range(n)]
    for edge in line_edges(1,m,k):
        atoms.extend(permutations(i for i in range(n) if edge>>i&1))
    edges={sum(1<<(a*n+b) for a,b in zip(x,y))
           for x,y in product(atoms, repeat=2) if x[0]!=x[1] or y[0]!=y[1]}
    # All 2^16 candidates, with all permitted ordered paths checked via membership masks.
    has_edge=bytearray(1<<(n*n))
    for edge in edges:has_edge[edge]=1
    for mask in range(1,1<<(n*n)):
        if has_edge[mask]:
            for i in range(n*n):
                if not (mask>>i&1):has_edge[mask|(1<<i)]=1
    maxima=max(x.bit_count() for x in range(1<<(n*n)) if not has_edge[x])
    cases=0
    cubes=[tuple(1<<(i*n+j) for i in (a,b) for j in (c,d)) for a,c in product(range(m),repeat=2)
           for b,d in product(range(m,n),repeat=2)]
    for x in range(1<<(n*n)):
        if has_edge[x]:continue
        cases+=1
        counts=Counter(sum(bool(x&pos) for pos in cube) for cube in cubes)
        assert sum(i*z for i,z in counts.items())==len(cubes)*x.bit_count()//4
        assert sum(i*z for i,z in counts.items())<=len(cubes)+sum(comb(i,2)*z for i,z in counts.items())
    assert maxima==4
    return {'distinct_path_supports':len(edges),'independent_subsets':cases,'maximum':maxima,'sample_cubes':len(cubes)}

if __name__=='__main__':
    import json
    cases=[(1,3,3),(2,3,3),(1,4,4),(2,4,4)]
    p={str(t):colorings(*t) for t in cases}
    print(json.dumps({'binary_colorings':p,'four_by_four_three_term_model':square_control()},indent=2))
