"""Finite stress tests for the insertion and both first-cut identities.
Run with assertions enabled. The analytic argument does not use these counts.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

assert __debug__
N = 150
AXIS = (0, 0, 1)


@lru_cache(None)
def neighbors(p):
    out = set()
    for d in range(3):
        for u in (-1, 1):
            q = list(p)
            q[d] += u
            if 0 <= q[0] <= q[1] <= q[2]:
                out.add(tuple(q))
    return frozenset(out)


@lru_cache(None)
def cost(p):
    return len({(i*x, j*y, k*z) for x,y,z in permutations(p)
                for i,j,k in product((-1, 1), repeat=3)})


def wt(a):
    return sum(map(cost, a))


def connected(a):
    pool = {next(iter(a))}
    seen = set()
    while pool:
        v = pool.pop()
        seen.add(v)
        pool.update(neighbors(v).intersection(a) - seen)
    return seen == a


def valid(a):
    return (any(not x for x,y,z in a) and any(x == y for x,y,z in a)
            and any(y == z for x,y,z in a))


def cuts(a):
    return {h for h in range(1, max(z for x,y,z in a))
            if all(y < z-h for x,y,z in a if z > h)}


def generate(tail):
    # Enumerate connected sets by their least site. When a mirror is
    # missing, the gap to it bounds the number of further sites required.
    def visit(a, frontier, blocked, mass, gap1, gap2):
        if tail or not (gap1 or gap2):
            yield frozenset(a)
        if not tail and mass + 6 * max(1, gap1, gap2) > N:
            return
        forbidden = blocked.copy()
        choices = set(frontier)
        while choices:
            q = choices.pop()
            forbidden.add(q)
            x,y,z = q
            if q < first or (tail and y == z) or mass + cost(q) > N:
                continue
            yield from visit(a | {q}, choices | (neighbors(q)-forbidden),
                             forbidden, mass + cost(q), min(gap1, y-x), min(gap2, z-y))
    limit = range(N // 6 + 2)
    roots = [AXIS] if tail else [(0,i,i+j) for i in limit for j in limit]
    for first in roots:
        yield from visit({first}, neighbors(first), {first}, cost(first),
                         first[1], first[2]-first[1])


def inserted(a, seams, W, short=False):
    q = W+2-int(short)
    result = {(x,y,z+q*sum(h<z for h in seams)) for x,y,z in a}
    markers = set()
    for k,h in enumerate(seams):
        start = h+1+k*q
        markers.add(start)
        for z in (start, start+q-1):
            result.update((x,y,z) for y in range(W+1) for x in range(y+1))
        result.update((0,0,z) for z in range(start+1,start+q-1))
    return result, markers


def inspect(a, tail, W, summary):
    lo, hi = min(z for x,y,z in a), max(z for x,y,z in a)
    eligible = set(range(max(lo,W), hi))
    good = sorted(h for h in eligible if all(y < z-h+W for x,y,z in a if z > h))
    if min(y for x,y,z in a) <= W:
        assert len(eligible)-len(good) <= sum(y>W for x,y,z in a)
    q = W+2
    B = 2*sum(cost((x,y,W+1)) for y in range(W+1) for x in range(y+1)) + 6*W
    for m in range(1, min(len(good),3)+1):
        for seams in combinations(good,m):
            output, tags = inserted(a,seams,W)
            assert connected(output)
            assert wt(output) == wt(a) + m*B
            if tail:
                assert AXIS in output and all(y<z for x,y,z in output)
            else:
                assert valid(output)
            actual = cuts(output)
            assert tags <= actual and len(actual) <= m*(W+q)
            recovered = {(x,y,z-q*sum(start<z for start in tags))
                         for x,y,z in output if not any(start<=z<start+q for start in tags)}
            assert recovered == a
            assert tuple(s-1-i*q for i,s in enumerate(sorted(tags))) == seams
            bad, labels = inserted(a,seams,W,short=True)
            assert not labels.issubset(cuts(bad))
            summary[m] += 1


def main():
    integer, prefix, loose, tails, axial, other = (Counter() for i in range(6))
    tails[0] = 1
    total = Counter()
    for tail in [True, False]:
        for a in generate(tail):
            n = wt(a)
            top = max(z for x,y,z in a)
            if tail:
                assert n % 6 == 0
                tails[n] += 1
            else:
                integer[n] += 1
            split = cuts(a)
            if split:
                h = min(split)
                lower = {p for p in a if p[2] <= h}
                upper = {(x,y,z-h) for x,y,z in a if z>h}
                assert (0,0,h) in lower and connected(lower) and not cuts(lower)
                assert (tail or valid(lower)) and AXIS in upper and connected(upper)
                assert wt(lower) + wt(upper) == n
            else:
                end = top > 0 and (0,0,top) in a
                if tail:
                    (axial if end else other)[n] += 1
                else:
                    (prefix if end else loose)[n] += 1
                for W in (2,3):
                    inspect(a,tail,W,total)
    for n in range(1,N+1):
        assert integer[n] == loose[n] + sum(v*tails[n-u] for u,v in prefix.items())
        assert tails[n] == other[n] + sum(v*tails[n-u] for u,v in axial.items())
    assert all(total[m] for m in (1,2,3))
    print("First-cut identities passed through",N,"cells.")
    print("Integer-centered shapes checked",sum(integer.values()))
    print("Nonempty strict tails checked",sum(tails.values())-1)
    print("Placements of one, two, three blocks",total[1],total[2],total[3])
    print("All shortened-block controls rejected.")


if __name__ == "__main__":
    main()
