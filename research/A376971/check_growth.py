"""Finite checks for GROWTH.md. Run with Python 3.10+ and assertions enabled."""
from collections import defaultdict
from itertools import combinations_with_replacement, permutations, product
from math import log
from random import Random

assert __debug__
rng = Random(376971)
core = {(0, 0, 2), (0, 1, 2), (0, 1, 1), (0, 2, 2), (1, 2, 2)}


def step(p, i, amount=1):
    q = list(p)
    q[i] += amount
    return tuple(q)


def neighbors(p):
    for j in range(3):
        for t in (-1, 1):
            yield step(p, j, t)


def connected(cells):
    seen = {next(iter(cells))}
    stack = list(seen)
    while stack:
        for p in neighbors(stack.pop()):
            if p in cells and p not in seen:
                seen.add(p)
                stack.append(p)
    return seen == cells


def chamber(p):
    x, y, z = p
    return 0 <= x <= y <= z


def gaps(p):
    x, y, z = p
    return x, y - x, z - y


def orbit(p):
    return {tuple(t * v for t, v in zip(s, q))
            for q in permutations(p) for s in product((-1, 1), repeat=3)}


def cost(p, half=False):
    return [0, 1, 3, 6][len(set(p))] * (8 if half else 2 ** sum(x > 0 for x in p))


def weight(piece, half=False):
    return sum(cost(p, half) for p in piece)


def row(p, r):
    return next((i + 1 for i, g in enumerate(reversed(gaps(p))) if g > r), 0)


def height(p, d):
    return sum(p[-d:])


def ends(piece, d):
    return (min(piece, key=lambda p: (height(p, d), p)),
            min(piece, key=lambda p: (-height(p, d), p)))


def path(start, stop, order):
    p = start
    for j in order:
        while p[j] < stop[j]:
            p = step(p, j)
            yield p
    assert p == stop


def shifted(p, d, t):
    return p[:-d] + tuple(x + t for x in p[-d:])


def reflected(p, d, k):
    return p[:-d] + tuple(k - x for x in reversed(p[-d:]))


def stack(family, d, r, t=25):
    # Here t only needs to exceed the test box side plus the spread.
    fit = [set(shifted(p, d, t) for p in piece) for piece in family]
    lo, hi = (shifted(p, d, t) for p in ends(family[0], d))
    bottom = lo
    body = set()
    bridges = set()
    intervals = []
    for j, orig in enumerate(family):
        piece = fit[j]
        assert all(chamber(p) for p in piece)
        assert weight(piece) == weight(orig) and connected(piece)
        assert {lo, hi} <= piece
        levels = [height(p, d) for p in piece]
        assert (min(levels), max(levels)) == (height(lo, d), height(hi, d))
        intervals.append((min(levels), max(levels)))
        assert not (body & piece or bridges & piece)
        body |= piece
        if j + 1 < len(family):
            x, y, z = hi
            k = (2 * z, y + z, max(x + z, 2 * y))[d - 1] + 1
            nxt = reflected(hi, d, k)
            join = set(path(hi, nxt, (2, 1, 0))) - {nxt}
            assert all(chamber(p) and height(hi, d) < height(p, d) < height(nxt, d)
                       for p in join)
            assert len(join) <= 3 * r + 2
            assert not (join & body or join & bridges)
            bridges |= join
            for i in range(j + 1, len(fit)):
                fit[i] = {reflected(p, d, k) for p in fit[i]}
            lo, hi = nxt, reflected(lo, d, k)
    assert connected(body | bridges)
    for j, (first, last) in enumerate(intervals):
        assert {p for p in body | bridges if first <= height(p, d) <= last} == fit[j]
    return body | bridges, bottom


def attach(body, bottom, d, pad):
    x, y, z = bottom
    base = set(core)
    if d == 1:
        body = {shifted(p, 1, pad) for p in body}
        z += pad
        turns = [(0, 0, z - 1), (0, y, z - 1), (x, y, z - 1), (x, y, z)]
    else:
        base.update((0, 0, i) for i in range(4, 4 + pad))
        t = y - int(d == 2)
        turns = [(0, 0, 3), (0, 2, 3), (0, 2, z), (0, t, z), (x, t, z), (x, y, z)]
    prev = (0, 0, 2)
    for p in turns:
        base.update(path(prev, p, (2, 1, 0)))
        prev = p
    assert base & body == {prev}
    base |= body
    assert not base.intersection({(0, 0, 1), (0, 0, 0), (1, 1, 1), (2, 2, 2)})
    assert all(chamber(p) for p in base)
    return base


def check_stacks():
    r = 2
    selections = list(combinations_with_replacement(range(10), 3))
    for p in selections:
        assert len(orbit(p)) == cost(p)
        assert len(orbit(tuple(2 * v + 1 for v in p))) == cost(p, True) >= cost(p)
    frontier = {frozenset([p]) for p in selections}
    groups = defaultdict(list)
    for size in range(1, 6):
        new = set()
        for piece in sorted(frontier, key=lambda a: sorted(a)):
            rows = {row(p, r) for p in piece}
            if 0 in rows or len(rows) != 1:
                continue
            d = min(rows)
            groups[d, weight(piece), ends(piece, d)].append(piece)
            if size < 5:
                for p in piece:
                    for q in neighbors(p):
                        if chamber(q) and q[2] < 10 and q not in piece:
                            new.add(piece | {q})
        frontier = new
    for d in (1, 2, 3):
        groups_d = [v for k, v in groups.items() if k[0] == d and len(v) >= 2]
        assert groups_d
        rng.shuffle(groups_d)
        tested = 0
        for family in groups_d[:8]:
            images = set()
            for pick in product(family[:2], repeat=3):
                body, bottom = stack(pick, d, r)
                base = attach(body, bottom, d, pad=0)
                longer = attach(body, bottom, d, pad=3)
                assert weight(longer) == weight(base) + 18
                assert connected(base) and connected(longer)
                images.add(frozenset(longer))
                if tested % 8 == 0:
                    residues = set()
                    for j, e in product(range(3), range(2)):
                        full = longer | {(a, a, a) for a in range(1, j + 1)}
                        if e:
                            full |= {(0, 0, 0), (0, 0, 1)}
                        cells = set().union(*(orbit(p) for p in full))
                        assert len(cells) == weight(longer) + 8 * j + 7 * e
                        assert connected(cells)
                        residues.add(len(cells) % 6)
                    assert len(residues) == 6
                tested += 1
            assert len(images) == 8
        print(f"Row {d} passed for {tested} ordered stacks.")


def check_cuts():
    for trial in range(120):
        # Smaller block caps also test frequent root clipping and component joins.
        N = rng.choice([4, 8, 16, 256])
        R = 2 if N < 16 else rng.choice([2, 3, 4])
        target = rng.randrange(30, 360)
        start = tuple(sorted(rng.choices(range(50 * N), k=3)))
        if trial % 3 == 0:
            start = (0, 0, 0)
        if trial % 3 == 1:
            start = (0, 0, 40 * N)
        pts, used, parent = [start], {start}, [-1]
        while len(pts) < target:
            k = rng.randrange(len(pts))
            q = step(pts[k], rng.randrange(3), rng.choice((-1, 1)))
            if q not in used and chamber(q):
                pts.append(q)
                used.add(q)
                parent.append(k)
        adj = {j: [] for j in range(target)}
        for j in range(1, target):
            adj[parent[j]].append(j)
        size, cuts = {}, set()
        for j in reversed(range(target)):
            size[j] = 1 + sum(size[i] for i in adj[j] if i not in cuts)
            if j and size[j] >= N:
                cuts.add(j)
        assert len(cuts) <= target // N and max(size.values()) <= 6 * N
        def crossing(r):
            return {i for i in range(1, target)
                    if any((x <= r) != (y <= r)
                           for x, y in zip(gaps(pts[i]), gaps(pts[parent[i]])))}
        radii = range(R, R * R)
        assert sum(len(crossing(r)) for r in radii) <= 3 * target
        r = min(radii, key=lambda r: r * len(crossing(r)))
        assert r * len(crossing(r)) * log(R) <= 3 * target
        cuts.update(crossing(r))
        for j in range(1, target):
            if not row(pts[j], r):
                cuts.add(j)
        groups, anc = defaultdict(list), {}
        for j in range(target):
            anc[j] = j if j == 0 or j in cuts else anc[parent[j]]
            groups[anc[j]].append(j)
        local = {}
        for j, indices in groups.items():
            rr = row(pts[j], r)
            assert all(row(pts[i], r) == rr for i in indices)
            assert rr or len(indices) == 1
            a, b, c = (min(v, 8 * N) for v in gaps(pts[j]))
            q = (a, a + b, a + b + c) if rr else (0, 0, 0)
            for i in indices:
                off = tuple(u - v for u, v in zip(pts[i], pts[j]))
                p = tuple(v + t for v, t in zip(q, off))
                assert chamber(p) and p[2] <= 30 * N
                if rr:
                    assert row(p, r) == rr and cost(p) == cost(pts[i])
                local[i] = p
        recovered = {}
        for j, indices in groups.items():
            if j == 0:
                q = start
            else:
                k = parent[j]
                direction = tuple(a - b for a, b in zip(pts[j], pts[k]))
                q = tuple(a + b for a, b in zip(recovered[k], direction))
            for i in indices:
                recovered[i] = tuple(v + a - b for v, a, b in zip(q, local[i], local[j]))
        assert [recovered[i] for i in range(target)] == pts
    print("120 tree cuts, clipped placements, and decodings passed.")


if __name__ == "__main__":
    check_stacks()
    check_cuts()
