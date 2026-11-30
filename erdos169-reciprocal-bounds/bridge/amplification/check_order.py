"""Exact order obstruction to an integer embedding of ordered triples."""
from itertools import combinations
import json
from check_sparse import build

def compatible_width(triples):
    # Coordinates are left endpoint, right endpoint, and negative midpoint.
    pts = sorted((a, c, -b) for a, b, c in triples)
    assert len(pts) == len(set(pts))
    n = len(pts)
    def less(i, j):
        return i < j and all(x <= y for x, y in zip(pts[i], pts[j]))
    edges = [[j for j in range(i+1, n) if less(i, j)] for i in range(n)]
    right = {}
    def augment(i, seen):
        for j in edges[i]:
            if j in seen:
                continue
            seen.add(j)
            if j not in right or augment(right[j], seen):
                right[j] = i
                return True
        return False
    for i in range(n):
        augment(i, set())
    left = {i:j for j,i in right.items()}
    chains = []
    for i in range(n):
        if i in right:
            continue
        chain = [i]
        while chain[-1] in left:
            chain.append(left[chain[-1]])
        chains.append(chain)
    assert sorted(v for c in chains for v in c) == list(range(n))
    assert all(less(i, j) for chain in chains for i,j in zip(chain, chain[1:]))
    # From unmatched left vertices take alternating reachability. Vertices
    # whose left copy is reached and whose right copy is not form an antichain.
    pending = [i for i in range(n) if i not in left]
    zl, zr = set(pending), set()
    while pending:
        i = pending.pop()
        for j in edges[i]:
            if left.get(i) == j or j in zr:
                continue
            zr.add(j)
            if j in right and right[j] not in zl:
                zl.add(right[j]); pending.append(right[j])
    antichain = sorted(zl-zr)
    assert all(not less(i, j) for i,j in combinations(antichain,2))
    assert len(antichain) == len(chains)
    return {'triples':n, 'width':len(chains),'incompatible_pairs':sum(map(len,edges)),
            'chain_lengths':sorted(map(len,chains),reverse=True)}

if __name__ == '__main__':
    paths, extra = build(20, 169)
    model = [tuple(sorted(e)) for e in paths]
    control = [(a,a+d,a+2*d) for d in range(1,20) for a in range(40-2*d)]
    result = {'model':compatible_width(model),'extended_model':compatible_width(model+[(*p,40) for p in sorted(extra)]),
              'integer_interval':compatible_width(control)}
    assert result['integer_interval']['width'] == len(control)
    for r in result.values():
        r['longest_chain'] = max(r.pop('chain_lengths'))
    print(json.dumps(result,indent=2))
