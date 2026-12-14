# SPDX-License-Identifier: Apache-2.0
"""Fixed polyhexes on a triangular lattice. Upper-bound checker by green87945.
Adapted by Darby Bailey and Codex from #295706 for response slack
and conversion of excess edge weights into a site factor.

Unfold a two-tile periodic decomposition, retaining the direct tip bonds.
Use a compensation for missing triangles and two positive boundary tables.
The README gives the proof and credits for the covering-tree approach.
"""

import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import json
import itertools as it
from itertools import combinations, product
from collections import Counter, defaultdict
from fractions import Fraction
from math import prod
import numpy as np


def role(v):
    return (v[0], *sorted(v[1:]))


def inside(sites):
    return tuple(sorted(role(z) for z in sites))


def zig(k, n):
    return ("z", min(k, 2 * n - 3 - k))


def face(u, k, n):
    return ("up" if u else "down", min(k, n - (2 if u else 3) - k))


def make(kind, n):
    """List scan operations, neighbours, retained positions and local factors."""
    m = n if kind == "U" else n - 1
    c = n + 1 if kind == "U" else n
    names = [(s, i) for s in "LR" for i in range(c)]
    grid = [(kind, i, h - i, m - 1 - h) for h in range(m) for i in range(h + 1)]
    bonds = {}
    tris = {}

    def edge(a, b, name):
        bonds[frozenset((a, b))] = name

    def tri(a, b, d, name):
        tris[frozenset((a, b, d))] = name

    for x, y in it.combinations(grid, 2):
        if sum(abs(u - v) for u, v in zip(x[1:], y[1:])) == 2:
            edge(x, y, inside([x, y]))
    for t in it.combinations(grid, 3):
        if all(frozenset(z) in bonds for z in it.combinations(t, 2)):
            tri(*t, inside(t))
    for s in "LR":
        net = [v for v in grid if v[1 if s == "L" else 2] == 0]
        fixed = [(s, j) for j in range(c)]
        up, down = (net, fixed[1:-1]) if kind == "U" else (fixed, net)
        for j in range(n - 1):
            edge(down[j], up[j], zig(2 * j, n))
            edge(down[j], up[j + 1], zig(2 * j + 1, n))
            tri(down[j], up[j], up[j + 1], face(True, j, n))
            if j > 0:
                tri(down[j - 1], down[j], up[j], face(False, j - 1, n))
        if kind == "U":
            for h, b in [(0, 0), (-1, -1)]:
                edge(up[h], fixed[b], ("q",))
                tri(up[h], fixed[b], down[h], ("c",))
    out = [v for v in grid if v[3] == 0]
    if kind == "D":
        edge(("L", 0), ("R", 0), ("q",))
        tri(("L", 0), ("R", 0), grid[0], ("c",))
        out = [("L", n - 1)] + out + [("R", n - 1)]
    ops = []
    ports = names.copy()
    for idx, x in enumerate(grid):
        near = [p for p in ports if frozenset((p, x)) in bonds]
        if idx == 0 and kind == "D":
            assert set(near) == {("L", 0), ("R", 0), ("L", 1), ("R", 1)}
        later = set(grid[idx + 1 :])
        keep = [
            j
            for j, p in enumerate(ports + [x])
            if p in out or any(frozenset([p, y]) in bonds for y in later)
        ]
        bonus = []
        for u in range(2):
            for mask in range(1 << len(near)):
                w = []
                if idx == 0 and kind == "D" and all(mask >> near.index((s, 0)) & 1 for s in "LR"):
                    w.append(("q",))
                if u:
                    w.append(inside((x,)))
                    occ = [p for j, p in enumerate(near) if mask >> j & 1]
                    w.extend(bonds[frozenset((p, x))] for p in occ)
                    for p, q in it.combinations(occ, 2):
                        t = frozenset((p, q, x))
                        if t in tris:
                            w.append(tris[t])
                bonus.append(w)
        ops.append(
            (len(ports), [ports.index(y) for y in near], keep, bonus, idx == 0 and kind == "D")
        )
        ports = [(ports + [x])[j] for j in keep]
    return ops, [ports.index(v) for v in out]


def inventory(n):
    """All sites occupied. Each step charges only its newly completed roles."""
    counts = [Counter() for _ in range(3)]
    for t in "UD":
        ops, _ = make(t, n)
        for _, _, _, costs, _ in ops:
            for key in costs[-1]:
                if isinstance(key[0], tuple):
                    counts[len(key) - 1][key] += 1
                elif key[0] == "z":
                    counts[1][key] += Fraction(3, 4)
                elif key[0] == "q":
                    counts[1][key] += Fraction(3, 5)
                elif key[0] == "c":
                    counts[2][key] += Fraction(3, 5)
                else:
                    counts[2][key] += Fraction(3, 4)
    assert [sum(c.values()) for c in counts] == [n * n, 3 * n * n, 2 * n * n - 1]
    return counts


def words(k):
    seq = [()]
    for _ in range(k):
        new = []
        for w in seq:
            new.append(w + (0,))
            if w and w[-1]:
                new.append(w + (w[-1],))
                continue
            for j in range(1, max(w, default=0) + 2):
                if j in w:
                    last = len(w) - 1 - w[::-1].index(j)
                    if (set(w[:last]) & set(w[last + 1 :])) - {0}:
                        continue
                new.append(w + (j,))
        seq = new
    return seq


def census(n, tile_period=3):
    assert n >= 3 and tile_period >= 3
    p = tile_period
    size = n * p
    t = list(product(range(size), repeat=2))

    def plus(x, s):
        return ((x[0] + s[0]) % size, (x[1] + s[1]) % size)

    def local(x):
        a, i = divmod(x[0], n)
        b, j = divmod(x[1], n)
        if i + j < n:
            return ("U", a, b), (i, j, n - 1 - i - j)
        return ("D", a, b), (n - 1 - i, n - 1 - j, i + j - n)

    def role(x):
        tile, coords = local(x)
        return (tile[0], tuple(sorted(coords)))

    def dist(x):
        a, b, _ = role(x)[1]
        assert a == 0
        return b

    def anchor_key(sites):
        return tuple(sorted(role(v) for v in sites))

    def kind(x):
        return local(x)[0][0]

    def tile(x):
        return local(x)[0]

    xs = Counter(map(role, t))
    es, fs = Counter(), Counter()
    edges = set()
    fronts = defaultdict(list)
    hubs = {}
    count = Counter()
    tip_triangle = Counter()
    side_ranks = defaultdict(list)
    for x in t:
        for s in [(1, 0), (0, 1), (1, -1)]:
            y = plus(x, s)
            e = frozenset((x, y))
            assert e not in edges
            edges.add(e)
            if tile(x) == tile(y):
                es["inner", anchor_key(e)] += 1
            elif kind(x) == kind(y):
                assert kind(x) == "U" and dist(x) == dist(y) == 0
                es["q",] += 1
                count[e] = 0
            else:
                u, d = (x, y) if kind(x) == "U" else (y, x)
                z = dist(u) + dist(d)
                es["zig", z] += 1
                fronts[tile(u), tile(d)].append((u, d))
                side_ranks[tile(u), tile(d)].append(z)
    assert len(edges) == 3 * size * size
    assert len(fronts) == 3 * p * p
    for (ut, dt), pairs in fronts.items():
        assert len(pairs) == 2 * (n - 1)
        assert sorted(side_ranks[ut, dt]) == sorted([*range(n - 1)] * 2)
        u_degree = Counter(x for x, y in pairs)
        d_degree = Counter(y for x, y in pairs)
        assert len(u_degree) == n and len(d_degree) == n - 1
        assert sorted(u_degree.values()) == [1, 1] + [2] * (n - 2)
        assert all(z == 2 for z in d_degree.values())
        # Walk the actual interface, confirming the zigzag role and ordering.
        nbr = defaultdict(set)
        for a, b in pairs:
            nbr[a].add(b)
            nbr[b].add(a)
        walk = [next(x for x, k in u_degree.items() if k == 1)]
        seen = set(walk)
        while nbr[walk[-1]] - seen:
            (nxt,) = nbr[walk[-1]] - seen
            i = len(walk) - 1
            assert min(i, 2 * n - 3 - i) == dist(walk[-1]) + dist(nxt)
            if i > 0:
                assert frozenset((walk[-2], nxt)) in edges
            seen.add(nxt)
            walk.append(nxt)
        assert len(walk) == 2 * n - 1
    for e in count:
        x, y = e
        (middle,) = {d for u, d in fronts if u == tile(x)} & {d for u, d in fronts if u == tile(y)}
        hubs[e] = middle
    # Every elementary face in the torus, counting both orientations.
    faces = set()
    for x in t:
        a, b, c = [plus(x, d) for d in [(1, 0), (0, 1), (1, 1)]]
        for vertices in [(x, a, b), (a, b, c)]:
            f = frozenset(vertices)
            assert f not in faces
            faces.add(f)
            fe = [frozenset(z) for z in combinations(f, 2)]
            assert all(e in edges for e in fe)
            us = [v for v in f if kind(v) == "U"]
            ds = [v for v in f if kind(v) == "D"]
            ntiles = len(set(map(tile, f)))
            if ntiles == 1:
                fs["inner", anchor_key(f)] += 1
            elif ntiles == 2:
                if len(us) == 2 and len(ds) == 1:
                    assert tile(us[0]) == tile(us[1])
                    fs["UUD", dist(ds[0])] += 1
                elif len(us) == 1 and len(ds) == 2:
                    assert tile(ds[0]) == tile(ds[1]) and dist(us[0]) > 0
                    fs["DDU", dist(us[0]) - 1] += 1
                else:
                    raise AssertionError(f)
            elif len(ds) == 1 and len(us) == 2:
                e = frozenset(us)
                assert e in count and hubs[e] == tile(ds[0]) and dist(ds[0]) == 0
                tip_triangle[e] += 1
                fs["c",] += 1
            else:
                assert len(us) == 3 and ntiles == 3
                assert len(set(hubs[e] for e in fe)) == 3
                (o,) = [v for v in f if (v[0] % n, v[1] % n) == (0, 0)]
                assert f == {o, plus(o, (-1, 0)), plus(o, (0, -1))}
                for e in fe:
                    count[e] += 1
                fs["H",] += 1
    assert len(faces) == 2 * size * size
    assert len(count) == 3 * p * p and all(x == 1 for x in count.values())
    assert count == tip_triangle
    for counter in [xs, es, fs]:
        for k in counter:
            assert counter[k] % (p * p) == 0
            counter[k] //= p * p
    return xs, es, fs


def physical_counts(n):
    S, E, T = census(n)
    s = Counter()
    e = Counter()
    t = Counter()

    def site(a):
        return (a[0], *a[1])

    for k, v in S.items():
        s[site(k),] = v
    for c, d in ((E, e), (T, t)):
        for k, v in c.items():
            if k[0] == "H":
                continue
            if k[0] == "inner":
                key = tuple(site(i) for i in k[1])
            else:
                key = ({"zig": "z", "UUD": "up", "DDU": "down"}.get(k[0], k[0]), *k[1:])
            d[key] = v
    return s, e, t


S = 10**26
D = 10**10
DEAD = np.uint64(2**64 - 1)
CHUNK = 32768


def require(condition, message):
    if not condition:
        raise ValueError(message)


def batches(n):
    for i in range(0, n, CHUNK):
        yield slice(i, min(i + CHUNK, n))


def radices(size):
    # Compact labels are named by order of first appearance. If a slot
    # introduces label j, at least j-1 earlier slots must be occupied.
    r = [min(i + 2, 12) for i in range(size)]
    require(prod(r) < 2**64, "key capacity")
    return r


def columns(keys, size):
    cells = [None] * size
    r = radices(size)
    for i in reversed(range(size)):
        keys, rem = np.divmod(keys, np.uint64(r[i]))
        cells[i] = rem.astype(np.uint8)
    require(not np.any(keys), "input key")
    return cells


def canonical(labels, keep):
    # A nibble at offset 4*j holds the new name of block j, or zero
    # if it does not yet have a retained representative.
    r = radices(len(keep))
    names = np.zeros(len(labels[0]), dtype=np.uint64)
    count = np.zeros_like(names)
    result = np.zeros_like(names)
    for j, i in enumerate(keep):
        block = labels[i].astype(np.uint64)
        shift = block << 2
        new = (block != 0) & (((names >> shift) & 15) == 0)
        count += new
        names |= (new * count) << shift
        result *= np.uint64(r[j])
        result += (names >> shift) & 15
    require(np.max(count, initial=0) < 12, "block count")
    valid = np.ones(len(result), dtype=bool)
    for j, v in enumerate(labels):
        if j not in keep:
            # A component can no longer meet the output side if every
            # representative disappears before the end of the scan.
            shift = v.astype(np.uint64) << 2
            valid &= (v == 0) | (((names >> shift) & 15) != 0)
    return np.where(valid, result, DEAD)


def choices(source, first, op):
    length, near, keep, costs, junction = op
    if first:
        left, right, _, _ = source
        size = len(left) * len(right)
    else:
        size = len(source)
    dest = np.empty((2, size), dtype=np.uint64)
    masks = np.empty(size, dtype=np.uint8)
    require(len(near) <= 7 and len(costs) == 2 ** (len(near) + 1), "factor count")
    for sl in batches(size):
        if first:
            i, j = np.divmod(np.arange(sl.start, sl.stop), len(right))
            old = list(left[i].T) + list(right[j].T)
        else:
            old = columns(source[sl], length)
        adj = [old[i] for i in near]
        masks[sl] = sum((v != 0).astype(np.uint8) << i for i, v in enumerate(adj))

        vacant = old
        if junction:
            # The two child tips meet directly even when the new site
            # is absent. In the occupied branch both already meet it.
            require(first and near == [0, 1, length // 2, length // 2 + 1], "junction")
            a, b = adj[0], adj[2]
            vacant = [np.where((a != 0) & (b != 0) & (v == b), a, v) for v in old]
        dest[0, sl] = canonical(vacant + [np.zeros_like(old[0])], keep)

        # Label 15 is reserved for the new occupied site and every
        # block touching it. The input alphabet is strictly smaller.
        occupied = []
        for v in old:
            touch = np.zeros(len(v), dtype=bool)
            for u in adj:
                touch |= v == u
            occupied.append(np.where((v != 0) & touch, np.uint8(15), v))
        dest[1, sl] = canonical(occupied + [np.full_like(old[0], 15)], keep)
    return dest, masks


def advance(source, first, mass, op, weights):
    dest, masks = choices(source, first, op)
    keys = np.unique(dest)
    if len(keys) and keys[-1] == DEAD:
        keys = keys[:-1]
    result = np.zeros(len(keys) + 1, dtype=object)
    costs = op[3]
    # Integer factors use a common denominator for each branch.
    factors = []
    for half in (costs[: len(costs) // 2], costs[len(costs) // 2 :]):
        depth = max(map(len, half))
        factors.append(
            (
                np.array(
                    [prod(weights[k] for k in w) * D ** (depth - len(w)) for w in half],
                    dtype=object,
                ),
                D**depth,
            )
        )
    for sl in batches(len(masks)):
        if first:
            _, _, x, y = source
            i, j = np.divmod(np.arange(sl.start, sl.stop), len(y))
            v = (x[i] * y[j] + S - 1) // S
        else:
            v = mass[sl]
        for b, (factor, den) in enumerate(factors):
            z = (v * factor[masks[sl]] + den - 1) // den if den > 1 else v
            # The extra final slot collects DEAD contributions.
            np.add.at(result, np.searchsorted(keys, dest[b, sl]), z)
    return keys, result[:-1]


def sector(ops, order, left_side, right_side, weights):
    left = np.array([w for w, _ in left_side], dtype=np.uint8)
    right = np.array([w for w, _ in right_side], dtype=np.uint8)
    gap = int(np.max(left))
    require(gap + int(np.max(right)) < 15, "child labels")
    right = np.where(right != 0, right + gap, np.uint8(0))
    keys = (
        left,
        right,
        np.array([v for _, v in left_side], dtype=object),
        np.array([v for _, v in right_side], dtype=object),
    )
    mass = None
    for i, op in enumerate(ops):
        keys, mass = advance(keys, i == 0, mass, op, weights)
    cols = columns(keys, len(order))
    require(sorted(order) == list(range(len(order))), "port permutation")
    answer = Counter()
    for labels, value in zip(zip(*(cols[i] for i in order)), mass):
        rename = {0: 0}
        w = tuple(rename.setdefault(int(b), len(rename)) for b in labels)
        answer[w] += value
    return answer


def tile_sum(kind, n, x, weights):
    ops, order = make(kind, n)
    size = ops[0][0] // 2
    # Disjoint sectors according to occupancy of the two far child
    # tips. Keeping those fixed saves RAM until the final scan row.
    split = size >= 10
    sectors = [[], []] if split else [[]]
    for w, v in zip(words(size), x):
        if v:
            sectors[int(split and w[-1] != 0)].append((w, v))
    answer = Counter()
    for left in sectors:
        for right in sectors:
            if left and right:
                answer.update(sector(ops, order, left, right, weights))
    return answer


def verify_transfer(xU, xD, weights, n):
    for size, x in [(n, xU), (n + 1, xD)]:
        require(len(x) == len(words(size)), "response length")
        require(x[0] == S and all(type(v) is int and v >= 0 for v in x), "response")
    require(all(type(v) is int and v > 0 for v in weights.values()), "weight")
    gain = Fraction(1)
    for kind, x, y, size in [("U", xD, xU, n), ("D", xU, xD, n + 1)]:
        upper = dict(zip(words(size), y))
        ans = tile_sum(kind, n, x, weights)
        require(ans[(0,) * size] == S, "empty set")
        # Every nonempty term uses at most area occupied sites of this tile.
        # The output zeros certify further missing sites along one side.
        area = n*(n+1)//2 if kind == "U" else n*(n-1)//2
        unit = 10**13
        rate = 2 * unit
        for w, v in ans.items():
            require(w in upper and v <= upper[w], "failed row " + str((kind, w)))
            if not any(w) or not v:
                continue
            visible = w if kind == "U" else w[1:-1]
            limit = area - visible.count(0)
            if v * rate**limit > upper[w] * unit**limit:
                lo, hi = unit, rate
                while hi > lo+1:
                    mid = (lo+hi)//2
                    if v * mid**limit <= upper[w] * unit**limit:
                        lo = mid
                    else:
                        hi = mid
                rate = lo
        print("sector", kind, "extra units", rate-unit, flush=True)
        gain *= Fraction(rate,unit)**area
    return gain


def check_weights(n, weights, bound):
    # Reconstruct each role independently on a 3-by-3 array of periods.
    expected = physical_counts(n)
    observed = inventory(n)
    require(tuple(observed) == tuple(expected), "incidence role census")
    sites, edges, faces = expected
    require(set(weights) == set(sites) | set(edges) | set(faces), "weight roles")
    require(all(type(v) is int and v > 0 for v in weights.values()), "positive weights")
    r = {k: Fraction(v, D) for k, v in weights.items()}

    def all_factors(counts):
        return prod(r[k] ** m for k, m in counts.items())

    require(bound > 0, "positive endpoint")
    require(all_factors(edges) >= 1, "bond mean")
    # One exceptional triangular face per period has physical weight 1/q.
    q = r[("q",)]
    require(q <= 1 and all_factors(faces) >= q, "triangle mean")
    # Charge a lost corner face to a lost terminal zigzag edge at that corner.
    # Charge the first three kinds of lost strip faces to the lost edges
    # one step farther in from that end. All these destinations are distinct.
    paired = [("c",), ("up", 0), ("down", 0), ("up", 1)]
    require(n >= 6, "separation of the two ends")
    for j, k in enumerate(paired):
        require(r[("z", j)] * r[k] <= 1, "paired charge")
    for k in edges:
        if k[0] in ("q", "z"):
            require(r[k] <= 1, "crossing bond")
    for k in faces:
        if k[0] in ("up", "down", "c") and k not in paired:
            require(r[k] <= 1, "other crossing triangle")
    return all_factors(sites), all_factors(edges)


def expand(size, entries):
    """Restore reflected entries. Every row will be tested separately."""

    def rep(w):
        names = {0: 0}
        reflected = tuple(names.setdefault(x, len(names)) for x in reversed(w))
        return min(w, reflected)

    labels = [rep(w) for w in words(size)]
    reps = sorted(set(labels))
    require(len(entries) == len(reps), "table size")
    lookup = dict(zip(reps, entries))
    return [lookup[k] for k in labels]


def main():
    require(__debug__, "run with assertions enabled")
    sites, edges = check_weights(N, WEIGHTS, UPPER)
    xU = expand(N, U_TABLE)
    xD = expand(N + 1, D_TABLE)
    gain = verify_transfer(xU, xD, WEIGHTS, N)
    # A connected k-site animal has at least k-1 edges. The constant
    # edge factor left outside the kth power does not affect growth.
    scale = 10**11
    low, high = scale, 6*scale
    while low+1 < high:
        mid = (low + high)//2
        if (sites * gain * Fraction(mid,scale)**(N*N))**3 * edges >= 1:
            high = mid
        else:
            low = mid
    upper = Fraction(high,scale)
    require((sites * gain * upper**(N*N))**3 * edges >= 1, "adjusted mean")
    print(json.dumps({"interval": ["4.8049", str(upper)]}))


N = 9
UPPER = Fraction("5.38637")
WEIGHTS = {
    (("D", 0, 0, 7), ("D", 0, 1, 6), ("D", 0, 1, 6)): 11739833833,
    (("D", 0, 1, 6), ("D", 0, 1, 6)): 8559495720,
    ("down", 2): 10000000000,
    ("down", 3): 10000000000,
    (("D", 0, 1, 6), ("D", 0, 1, 6), ("D", 1, 1, 5)): 10190546249,
    (("D", 0, 1, 6), ("D", 0, 2, 5), ("D", 1, 1, 5)): 9706930900,
    (("D", 0, 1, 6), ("D", 1, 1, 5)): 10336128097,
    (("D", 0, 2, 5), ("D", 0, 3, 4)): 11214942334,
    (("D", 0, 2, 5), ("D", 0, 3, 4), ("D", 1, 2, 4)): 8912765160,
    (("D", 0, 2, 5), ("D", 1, 1, 5)): 10323430276,
    (("D", 0, 2, 5), ("D", 1, 1, 5), ("D", 1, 2, 4)): 9067188596,
    (("D", 0, 2, 5), ("D", 1, 2, 4)): 11208659403,
    (("D", 0, 3, 4), ("D", 0, 3, 4)): 11312442004,
    (("D", 0, 3, 4), ("D", 0, 3, 4), ("D", 1, 3, 3)): 8701602797,
    (("D", 0, 3, 4), ("D", 1, 2, 4)): 11215667977,
    (("D", 0, 3, 4), ("D", 1, 2, 4), ("D", 1, 3, 3)): 8627178008,
    (("D", 0, 3, 4), ("D", 1, 3, 3)): 11485037398,
    (("D", 1, 1, 5), ("D", 1, 2, 4)): 11447043423,
    (("D", 1, 1, 5), ("D", 1, 2, 4), ("D", 1, 2, 4)): 8884837369,
    (("D", 1, 2, 4), ("D", 1, 2, 4), ("D", 2, 2, 3)): 8563172046,
    (("D", 1, 2, 4), ("D", 1, 3, 3), ("D", 2, 2, 3)): 8531703318,
    (("D", 1, 3, 3), ("D", 2, 2, 3), ("D", 2, 2, 3)): 8409752094,
    (("D", 2, 2, 3), ("D", 2, 2, 3), ("D", 2, 2, 3)): 8416140090,
    (("U", 0, 3, 5), ("U", 0, 4, 4), ("U", 1, 3, 4)): 8764807094,
    (("U", 0, 3, 5), ("U", 1, 2, 5), ("U", 1, 3, 4)): 8817301856,
    (("U", 0, 4, 4), ("U", 1, 3, 4), ("U", 1, 3, 4)): 8597007225,
    (("U", 1, 1, 6), ("U", 1, 2, 5), ("U", 1, 2, 5)): 9343825334,
    (("U", 1, 2, 5), ("U", 1, 2, 5), ("U", 2, 2, 4)): 8806970687,
    (("U", 1, 2, 5), ("U", 1, 3, 4), ("U", 2, 2, 4)): 8687269386,
    (("U", 1, 3, 4), ("U", 1, 3, 4), ("U", 2, 3, 3)): 8497044217,
    (("U", 1, 3, 4), ("U", 2, 2, 4), ("U", 2, 3, 3)): 8451747345,
    (("U", 2, 3, 3), ("U", 2, 3, 3), ("U", 2, 3, 3)): 8338547160,
    ("down", 0): 12315403700,
    ("down", 1): 10000000000,
    ("up", 0): 16724733245,
    ("up", 1): 11200134038,
    ("up", 2): 10000000000,
    ("up", 3): 10000000000,
    ("z", 0): 5095354712,
    ("z", 1): 5979168430,
    ("z", 3): 8928464308,
    ("z", 4): 10000000000,
    ("z", 5): 10000000000,
    ("z", 6): 10000000000,
    ("z", 7): 10000000000,
    (("D", 0, 0, 7),): 2813829989,
    (("D", 0, 0, 7), ("D", 0, 1, 6)): 9031056114,
    (("D", 0, 1, 6),): 2012502632,
    (("D", 0, 1, 6), ("D", 0, 2, 5)): 10778654206,
    (("D", 0, 2, 5),): 1765273715,
    (("D", 0, 3, 4),): 1758104795,
    (("D", 1, 1, 5),): 1748845009,
    (("D", 1, 2, 4),): 1638598589,
    (("D", 1, 2, 4), ("D", 1, 2, 4)): 11253789090,
    (("D", 1, 2, 4), ("D", 1, 3, 3)): 11945332518,
    (("D", 1, 2, 4), ("D", 2, 2, 3)): 11812633660,
    (("D", 1, 3, 3),): 1606688547,
    (("D", 1, 3, 3), ("D", 2, 2, 3)): 11750817913,
    (("D", 2, 2, 3),): 1590807301,
    (("D", 2, 2, 3), ("D", 2, 2, 3)): 12000529779,
    ("q",): 1344298796,
    (("U", 0, 0, 8),): 4009723673,
    (("U", 0, 0, 8), ("U", 0, 1, 7)): 8125531971,
    (("U", 0, 0, 8), ("U", 0, 1, 7), ("U", 0, 1, 7)): 14469382363,
    (("U", 0, 1, 7),): 2264597654,
    (("U", 0, 1, 7), ("U", 0, 1, 7)): 6743991604,
    (("U", 0, 1, 7), ("U", 0, 1, 7), ("U", 1, 1, 6)): 11565573415,
    (("U", 0, 1, 7), ("U", 0, 2, 6)): 10133597732,
    (("U", 0, 1, 7), ("U", 0, 2, 6), ("U", 1, 1, 6)): 10711164454,
    (("U", 0, 1, 7), ("U", 1, 1, 6)): 9384724284,
    (("U", 0, 2, 6),): 1854209280,
    (("U", 0, 2, 6), ("U", 0, 3, 5)): 11096202457,
    (("U", 0, 2, 6), ("U", 0, 3, 5), ("U", 1, 2, 5)): 9254464022,
    (("U", 0, 2, 6), ("U", 1, 1, 6)): 9343754904,
    (("U", 0, 2, 6), ("U", 1, 1, 6), ("U", 1, 2, 5)): 9629827157,
    (("U", 0, 2, 6), ("U", 1, 2, 5)): 10665625092,
    (("U", 0, 3, 5),): 1761278836,
    (("U", 0, 3, 5), ("U", 0, 4, 4)): 11318621672,
    (("U", 0, 3, 5), ("U", 1, 2, 5)): 10813683745,
    (("U", 0, 3, 5), ("U", 1, 3, 4)): 11332078357,
    (("U", 0, 4, 4),): 1751216287,
    (("U", 1, 1, 6),): 1873346189,
    (("U", 1, 2, 5),): 1690148109,
    ("z", 2): 8119912221,
    (("U", 0, 4, 4), ("U", 1, 3, 4)): 11393560151,
    (("U", 1, 1, 6), ("U", 1, 2, 5)): 11000023401,
    (("U", 1, 2, 5), ("U", 1, 2, 5)): 10673187500,
    (("U", 1, 2, 5), ("U", 1, 3, 4)): 11807236726,
    (("U", 1, 2, 5), ("U", 2, 2, 4)): 11609955217,
    (("U", 1, 3, 4),): 1616229673,
    (("U", 1, 3, 4), ("U", 1, 3, 4)): 12044574646,
    (("U", 1, 3, 4), ("U", 2, 2, 4)): 11504449511,
    (("U", 1, 3, 4), ("U", 2, 3, 3)): 11798606378,
    (("U", 2, 2, 4),): 1607596044,
    (("U", 2, 2, 4), ("U", 2, 3, 3)): 12033558754,
    (("U", 2, 2, 4), ("U", 2, 3, 3), ("U", 2, 3, 3)): 8421609373,
    (("U", 2, 3, 3),): 1582020870,
    (("U", 2, 3, 3), ("U", 2, 3, 3)): 11930951288,
    ("c",): 19625718456,
}

U_TABLE = [
    int(x)
    for x in """
100000000000000000000000000 238661959805032436852588544 99830116004732345708969984 62853567984117789971447808 82774095311704847267397632
5678600014527854333132800 86637163200629215495979008 27542643127611060022935552 17255077877458806534832128 78803822678492150660857856
2718060494434916018159616 108276501647943050383589376 2865695315234261787738112 1622266472626467593256960 35301388635193178215940096
22270483807051535813181440 23897158428706572297306112 1551038916855821181648896 24969341558771355112964096 7913039282783011687366656
4955034271911695186132992 78287613884633488562323456 1513227510726536923709440 125799553513282805423931392 1350004821520394915676160
765256221556680517746688 45755649078289848286052352 28798707273217928459190272 2591165841441780186218496 169269724530537058533376
2306460020026532622761984 802460413079192399249408 484105006042823052492800 29287879723878471415365632 115073123324813197180928
1736149510710854170968064 31019099099269395493421056 9736079142050520576819200 6119043819060510599413760 23162208555554980308713472
760413493390031858958336 31718152985349042212962304 794434875514414704885760 450465948290024898297856 10346919298144912644505600
6529930940244751114305536 6986138877039539700891648 443147980720450880667648 7308319193457960303984640 2310676217323006369726464
1448098482614733652361216 918112871775104344784896 140212614269906706134728704 733191963773723956215808 417199456606784407470080
53494319665835381692039168 33693242814270327056498688 1196238952112903338065920 82620922865155758358528 1012670375795975031619584
371860490243878078644224 222799998161062855704576 38347068588144497340186624 96309378556474186268672 2345086536629230915026944
40456414676454358065872896 12725936226965783459135488 7996471748178156409847808 2552374510420206270021632 89162584401287321747456
3107424261044686787969024 87550807459971033202688 49572852413747450347520 986676165664813084573696 615766143018396377153536
725128336098479948431360 44006235987923779452928 713634291618983054409728 233691893332612116119552 144335500141922621587456
28128125662179844220256256 90984667803870476369920 802102261378633957376000 38915193038880544468762624 52276169515281271488512
30283166961423991439360 886091934250237771644928 502539454193655623974912 12715973394374456095277056 8038949368448298103341056
8511673396605635044311040 15166033768916881244160 520624059044775931674624 8965680612146855580532736 2821328202189967647047680
1772139598610405743656960 427629062215689270460416 37127646766631505572659200 378183684920212730150912 214614987753199205613568
13484880340566728134098944 8494113618161574336266240 721016193545484862750720 47164717503751657619456 641592432806533707857920
223576558820309040365568 134973554191009469956096 8640701909092141918846976 33583586383313294589952 506863205561225904652288
9164324843231418278477824 2871830526225321056796672 1806605247059013394235392 6814180771894014171414528 218185718258220174147584
9339855403432604501803008 228097424079342807285760 129487962346853895241728 3045701946033463038574592 1923841914646648663834624
2052709193186311183269888 128934672616104419917824 2151541441689809955323904 679048137380744096907264 426011328873932800393216
606730474290892339412992 158211598084504130634645504 449050515549445511184384 256757488330336855130112 61937339559086012432908288
39052272756225841393827840 658972402870060538920960 47351750142844773335040 534865699568250335002624 206035006744750448443392
122889275580215122198528 46670134991729452690440192 74792287702960767500288 2935110925232411240300544 49209107468057231457517568
15498934056638546670780416 9742920797145120601276416 43819548107218830229504 1406536300830479360196608 43596594027594556375040
24649014008944481271808 441630144742996435795968 274542360642432750583808 341566874771156077903872 21204888564080299737088
325682968202175517294592 109735461071904082755584 67406032977406961123328 81272173986174721851392 1141565101687543043194880
52964445523612163284926464 44034744430560544817152 25841386753837255098368 1244573244580447221972992 706029770533492104364032
17272386085794165932687360 10925307405825260298174464 11588994214056444683091968 13948478330550163079168 715780563217005401866240
12201429514503487460737024 3840574183439783241449472 2413084321546018054209536 52823949713795289448448 3809099271358093092454400
44885562349466347896832 25498050804150364536832 1350039044080227001040896 847178973283388831563776 80756982020141303726080
5359582229316785668096 70264643579873593393152 25027657647431497023488 15054301483894216589312 839055199519540934344704
4707546820873755820032 44749470818919065321472 883547231321297717821440 276181797426216646475776 173350491292326151847936
22742425371296019775488 940416754129598110760960 23052227493657996951552 13097252048016651583488 304322150133562374881280
191325717496325493227520 212008857438069851160576 12875989771380787773440 216534960690240604340224 69377628474089272246272
43282552087241337864192 69875462652351297355776 450103759155351332585472 47335854167244732480094208 43760017956227585671168
25351866764345768673280 417707047060211276709888 236680065548411933294592 17208512630783516463857664 10852669201134346464919552
46636459538848575127552 3849313656533309980672 32790944425520826155008 14927064564022720331776 8793467760614641238016
214166336408937791488 53741040216773406752768 758416093438683725692928 259942305703185596022784 157358943736045068353536
11053271596290396376793088 10310429784395059560448 30127402735836009070592 650649503243258210287616 11748444699815426889089024
3677775645896416985874432 2316202054275689818882048 13331722033976924176384 259790731882832318169088 11914816269213086387273728
7006622215701436301312 4140038147859924647936 279920990998858576166912 158860809684052864925696 3885339004831485290086400
2457447399240181976399872 2608037689697313547616256 2320896434374757580800 161180554019401533227008 2744635820653101788954624
863972807742517388771328 542826583817171895320576 265943672678895782461440 42476788440457874375704576 210790988542974665687040
120051870980642359476224 16181578225536977323687936 10200125167793265690279936 23651824562271065997312 288604874381681334681600
106286012498820785504256 63698032305209077661696 28416690236857140641792 705905379605219662364672 12245276989604767268339712
3847200203396676637949952 2419581440047782635241472 25324151195860130070528 883281034409178967310336 24898894387288920293376
14097933672848241459200 280318378870922692001792 175013423742424600018944 206270890019211718950912 12535925677327764160512
202949020372976881631232 66519275117041395171328 41100667951056739631104 27255976044670423662592 239443661483789915258880
11794664219629805272825856 15437865603730214223872 8973079994316838928384 265431824392195107979264 150630186228067141156864
3851339724116539715092480 2436955341284034358542336 2575118624939417404440576 4576464493007462727680 156801048324007960510464
2717170896008674101166080 853931764427249451794432 536878112762906739212288 125475198852994493841408 11214092351639228155691008
110981029475291274149888 63019685817270084304896 4069646413216933434359808 2565690292455609206833152 13852209950628067147776
189026152453909757558784 65787927051196465938432 39752620738066845270016 9870295244253685612544 152594997943952776101888
2770389665437227103027200 867175457525091232907264 546013863478849553039360 64898500554902334341120 2819305866549357698875392
68013342342830425636864 38637559589304618975232 918844046230027256201216 580922028017369881772032 618450394159614984716288
38693099984954721304576 649439647447941034016768 204700688772706519220224 128546755823882710548480 469313748567302426591232
201140982665158401451884544 329097716169202523439104 189085550526099254935552 80004883573211127829495808 50488206773542419727122432
33216493800848141320192 352315538741092090380288 141276404706026148855808 84045047056787159646208 63709487130318074806272
3979905653123406494695424 65314331850692436865056768 20590735956770531793960960 12948359991421434838646784 27902268510782277812224
835943669559856503717888 27911606786558347182080 15748793504824960221184 260525704254712960778240 161232465737774385856512
13367363086331303428096 195132595602817672019968 67634251096053694595072 41352415288003655630848 73212928897246543478784
1649773343857955494166528 73940576951604614979911680 37876642985570111324160 22485757617890731753472 1784120365728620517261312
1012170965883000562122752 24083795694486367271649280 15241062697801614066974720 12833083429125399511040 1010763752732696701304832
17037513374669134303854592 5364798089798591132467200 3371710934170938885799936 28831315321113160974336 1934327047730033074372608
24620829361774042021888 13982827893283306340352 680654857433089486880768 426410666343163980939264 2959502167143165198336
38922195378788733288448 13894262415696074899456 8350689096481742258176 2526168950528243924992 21738517287143926136832
438355920532623075573760 137039031900657982373888 85912367308971509284864 12253242123553748287488 481378568280727036624896
12400631201124845617152 7036789332863553110016 154980532505963059478528 97169514832547865952256 6781597622398136352768
111203616703211215257600 36205134946207707168768 22508381911284998733824 72505876963927076634624 740326737387697448419328
73923635495699730086756352 43376667529351406813184 25334702148727584325632 385796397017994346102784 26840190880693965824196608
16935448152531940570824704 3697154473514193387520 29860575554917992759296 14183242750864098590720 8372403382229005238272
273715753240898306048 86894287984471239032832 1217079657925395265617920 418374513603266356445184 253220610870863187673088
11144790280829954686976 51358007108925527162880 1012773613018622294228992 18307751166972158550212608 5727754224476225712160768
3609136316109962172432384 14189739588785585258496 411747794751014838468608 18598876653402226031591424 7145189852814219673600
4270276364264954396672 440806015588671447629824 250251457242843899232256 6060007928647628072419328 3834707853862371537715200
2516738142787088678912 252566045214314447503360 4284406420818871288070144 1348417025719949735231488 847536848596991758827520
36145779958000627220480 4773856932422578776047616 15921305532508298805248 1123343790355625516466176 3054591284570737868800
36278306318367036801024 13586245837721769607168 8128408067943958577152 4090864813779266830336 72021244385056352370688
1313487619702843517173760 411505531338968904237056 258798385261485670531072 3088096067460204593152 104926588676836100669440
3052146311321314394112 1728272019584054460416 33154698456186579058688 20663650998357854257152 1517122961340256485376
24176364252059798601728 8011589512724905721856 4939005709312503840768 4136455653296691478528 22192526858724308942848
1218385108468085293056000 2311341719070780424192 1347153609610186719232 25137937143344618536960 14290670332797918380032
397890996180898317074432 251740282817302470066176 699333482819062595584 15464233408908184518656 280136709183713436499968
87775914450977457963008 55212916145355686412288 14378421597233802641408 1226744034935297726742528 7052664721102698708992
277546302733786059636736 1514052558523743600640 20332575035374587346944 7158992511035021197312 4321286328718244970496
1228143252212111900672 15652150894082656305152 296514830789057812889600 92644244602200094932992 58303706218852801052672
7043909050671924510720 306379523172010590994432 7300392691496916090880 4152211053885038526464 99521136998534214582272
62814788236085037105152 4169652257384848424960 70590953104414737432576 22408972909916595421184 14045227812014711111680
59687400552674212446208 315969563700663299342336 63181588986172854643982336 21984733005016180195328 148002121504258015625216
15194392800141296342663168 3488678801840648224768 31874222620692816330752 14076586569658770915328 8331098108979755089920
43162881704046592000 30054182382231634313216 379495285921867917950976 137092680562851205611520 82329303327871969787904
9146948776130075688960 30827319168681881108480 1055337234126243224354816 18278388018136941319946240 5738652054665076712407040
3612009665174176431865856 2266799787544296030208 54019105224543967379456 1296383653778896453632 16338408098183983923200
9954076171758058078208 1056138410928657268736 12997779608182068346880 4942951792628424769536 2979274107234654617600
263339539596959711232 33637925807186650333184 1215997137740073330016256 108983110709983838208 68943443742056914944
18780172190647253467136 386783039221117359226880 241929862716788083523584 50053959266424193024 16865823820367328706560
278741823411469034717184 90517739361753901301760 56055241103671369400320 10547593807929158926336 27651860123416187109376
358910046032031448563712 17663455728881433176965120 5227113982303311757312 3137389331997097721856 9409996345812313964544
225875235061635571777536 5763850110565082351009792 3650036743264741592399872 1883448328643953557504 4540561773581164347392
235010420255892902510592 4069838876221925561991168 1278105265250888698560512 804178244247643398078464 12205902514397219127296
170302024745297037492224 16696567876900466053873664 4189553083295716605952 87889544741313612611584 3823893959162549432745984
599320757951151996928 4701917233148769861632 2286050031589675761664 1350770169939129794560 49910261220359929856
19660814042013892608000 273665324781040060858368 94355592075233105805312 57094618462916515463168 1910878354708151402496
12257506624833826324480 228075610710624387989504 4134035562706110169219072 1293060632676365483638784 814847915864382467211264
2416468132319926943744 93383654730783403278336 4199129875459650650898432 1193387525455886680064 716969650163321405440
56517888043931333033984 1368087764731573416493056 865756406765546098393088 432084480281650397184 57055738143526896009216
967300024389478738034688 304422142727864568512512 191354951735105445429248 192052813695780864917504 52659536540023945147973632
80840883465358502002688 12992035281793697196277760 14843470524094340923392 166807966300345234096128 64475227650630090752000
38458960969219658743808 23962058390003509100544 973425543818790750388224 16364239927708976481828864 5149415337512952297160704
3239434945811381017903104 13650090468138498916352 436800530982885415452672 7680206152194258370560 85222732501100420661248
6611372141947849277440 101198286768257858797568 34159572579887871950848 20983447378796975489024 26213258271161090834432
376821079243893342470144 17607755231830494582669312 8280357691892268269568 233536894225781394243584 3632596381962583536566272
4517550540660882800640 237306975969280104857600 4056338774159920268836864 1275616300156039515340800 802096844404918021259264
16329326303129836191744 1180745747942710513238016 7892335697423638724608 262620837344429484277760 1660803038420333756416
21779187129943045701632 7756144840133482381312 4665899740362085236736 1449765889274409648128 13875758403325851074560
273896095101802061496320 85588052234682664747008 53738644316407526850560 7056365582130823036928 291695010245487510945792
4067288569931769053184 59336341067354431553536 4000005661877426192384 67181900811400751611904 21536484448129156907008
13439134189697770717184 22914607431802477871104 147101265215243899895808 15766158867736580755292160 8235181378937856983040
77659033142778451197952 3614957616794805353840640 1238559349027540566016 10427367071059112099840 4792214752332608438272
2825013570854887358464 74558961164766199808 17664350887007754387456 250139910679311939534848 51848465291494259949568
3417663877604414324736 9724781756722955943936 216444062831437779304448 3914448166108914968952832 1224357826464831896551424
771663186213004606701568 4400435817974461366272 85766895909495122165760 3967629008481132969197568 1355094492222804459520
52597209601927892959232 818478011582691695132672 770000897987697967104 53508760366043480719360 913976024126995061276672
287432085611941503959040 180731677026987997659136 85334481523523754917888 14092509771046141317611520 38532386514030706032640
3384190112136837556338688 7596036014871324655616 92825558087574107455488 20482737391250213699584 9126659626780754706432
233868184574357867069440 4063556122436254304305152 802853805544235880939520 8142421741989998362624 285260423422447787704320
4536810401229404897280 56548289956432331145216 4042746995685339955200 65541978601778004885504 21465433179355120402432
13271611412608549126144 8763572723335487815680 79082265542285089308672 3916595574221060993712128 2876385894272867500032
49832724532023772839936 809332332324005374590976 1474474096692272824320 51964204057369990135808 902307595844122570653696
283324852146666790191104 178263678571082864918528 40838052395474579619840 3717625597258176000950272 20564527093133191675904
850735829444380835446784 4527886737480690434048 61976909904045649428480 13022829834380876185600 3192012099763977060352
50562211708029378756608 919009150494052517412864 181115289791673787219968 21335276460961475592192 934566189680125630480384
12735382974146637987840 192611662445394601705472 12790659122084859346944 215288348349778265899008 67794394086837812461568
42606117481591055843328 697445912144819492225024 500573725826960241025089536 270909106407423197839360 127046569849036814793310208
45898791387259799076864 462735748277498963558400 114092697880201527296000 101143134348938445848576 10332565247466650667581440
166957363515115124580941824 33130426534459574105145344 36055741595299625304064 1018940286842236087304192 20351118484347251851264
194637258890751065980928 17195370935838763384832 239667792858630114508800 51980723542169730678784 119739501227387169800192
4438659823122891726127104 194152080514941683008274432 35798722788395443027968 2708423036550006152626176 40005654815952010798432256
21323483615596436783104 2679178447802937315950592 44748452314625047403692032 8860453422631591102906368 33731494183791088369664
2115429802372806444318720 16363361609764443258880 462732509101159945863168 3475402967444429996032 45464846520178222039040
9797900659363451764736 2937011147317782773760 22848857577177460244480 470168482841900343099392 92054021287979857739776
14245688757706232430592 531119332259993785204736 8145428501633908604928 106417270125604112433152 7734746992515962896384
123168827228558098169856 25297338194229460992000 125938088753093125603328 203725389683333233113038848 42678536985604243062784
1096619601124252568256512 46670877127452956834136064 6021406035194560905216 46420190001003568824320 13562625733693771087872
548615030215716765696 246076942932424752365568 3429432572415219295322112 714636352605704480096256 19974723809439373066240
149395362402319449718784 2794413693195146806427648 50416243270330030063878144 9939981602560739473620992 25124215594099308232704
1151180451135186152718336 51279795852298217102245888 7371274349863489241088 696573092395465872244736 10571135894872784401072128
4521814441831174766592 699891742860420877123584 11814292395349442966847488 2337751405058116024270848 15915293335686880428032
1038004601543069081272320 3061163237743472934912 36435942647259635646464 8165687639818670964736 4059554362804670038016
65041527410919447986176 1203272574038108419391488 236896239700085930196992 3132166525522162483200 106378678587830202007552
1748617022270205853696 20944247095054605221888 1537754385484089393152 24512090968282353369088 5016895799931011334144
4056167420422917718016 19481019937355229822976 1098922076636520002879488 1321279140097337589760 12623191207017772482560
227000749126292361707520 685722904751839510528 13776012465980575842304 252509462021607383891968 49735612148363969953792
6967018293455278309376 258920365447098920861696 1492899549473278525440 19930631194344247263232 4253877866139944484864
1224332543104221446144 14264546198652308160512 274496303317820567977984 53929181922640942596096 6825314245246631018496
288247184382880930332672 4003349782390739304448 58830382200867715547136 3982126534166636920832 66530571237310532157440
13342475509297508777984 42763709114783276990464 475019459578614652076032 46680372455438892488720384 6572916125449967370240
57259694999125576646656 15528758868009660973056 110614922967955308544 96023690604047220342784 1206287304941465377964032
262296504244998252789760 19128504653324572688384 100666734165657328287744 3239332264098051473276928 56121274509823498887626752
11089980727365568101875712 91741192061408684015616 2313991558370966896640 16757252830488812322816 1909052116710605979648
22313626046263212376064 5272670586138658865152 651801965868910247936 3827112567956864468254720 168306903133623549952
59441663370170090913792 760828043759451556020224 124755782559438192640 53263753224406316351488 877648147120769963393024
176676444352316329426944 21997629693034441474048 54160972448940241270603776 6393976741421331251200 31130680284974197768192
691859730565508605411328 11193229986370588524937216 3980176873443131129856 15092410443104908214272 720541924201234706726912
12479898768734883506290688 2465939616802039037689856 8384290105473335558144 273070974360229221761024 11743595053642530464727040
1161891238938438795264 8716383591459156131840 2607787250971064664064 115819513692844949504 60912890445509855019008
845229946436047626829824 176543417064192372375552 4045873260136766111744 38743910141515010146304 700207235894781650403328
12693182872227854585692160 2501898251110291328729088 5059589146070739845120 12896885847284004352425984 1466550950104371560448
174050069364906431348736 2658999159408808815493120 916786731032812453888 175531980296425427697664 2971097517830661226889216
587806410841348397596672 19033144346247207845888 2511147287409292191203328 3440541566960193765376 37932747829692883533824
8846712392700569583616 5899988660222941986816 178612028861918734188544 3101733756224076033032192 612839814671078332039168
1726112763547123449856 18658867923565554958336 1478387342156841615360 22303041460740177264640 4659491436658089263104
2057794638150896975872 40927395517302430498816 668532571352470852206592 1138931013191332397056 42495046581841421139968
745599619664844318310400 147213387667274672898048 1681697058439998734336 54518050184722997313536 354398116578811052032
4660098520019773685760 999212375934543462400 307846968977397186560 2828698724793507643392 56550987849734018826240
11088151898338793357312 860200743852598886400 12353137098754233466880 840867510429475799040 14043957770787735207936
2822358142714923450368 2149363134147227811840 12322335943548758654976 639695073957552515448832 320886753788345057280
2673228253166966931456 730297162148939825152 20340821987365285888 40862469539479502716928 8425297921111816667136
904750489429407563776 1410159539606713270272 37757471222589825220608 693252926638304020922368 136547620153711419981824
355876197375712428032 8896030875194609369088 144504348762435133374464 203954247106659647488 9219578974850284257280
161189033098797719224320 31831511786235526905856 7627975160354794635264 637550545512272836427776 17766923235168440287232
3961825343942636863488 1921091255152470654976 757447937764428458491904 149433427006897476599808 859095373151115411456
10528391410832589717504 763011687652922359808 12259994226922551771136 2497393441783319887872 617274118029982040064
8790902302753371979776 148889216932000835829760 324308616369974345728 9330051701802634575872 165842326611237518966784
32720967215742615289856 3856492259475204866048 159320881329140028932096 11454668832309703081984 2418965625182798479360
628490416414238703616 171338363445523091816448 33725411716699976105984 2371841834894653128704 36085173063645113876480
2391024872706281046016 40453663673177469878272 8034430344456671592448 37077229409350837075968 200969215194949987860480
41248101505543981062160384 54066407006272294486016 14205417541261018005504 20639313569587265536 440785180927980294111232
99644513954731799871488 15938341639239480901632 52039336272155776777191424 10302833354506267363639296 2292940004063529926656
18780232560294886375424 24125082848474079166464 5515693856897100677120 27985971935676297216 20527105787026076598272
236472313826923700551680 21376683800266317824 278528181199659467800576 57158106799243693916160 5550998765573489295360
18583953213811404570624 745635746159205996822528 11579750727243540658651136 3464201662008342872064 9699459326304483016704
12930727346829393106305024 2557100380244979602161664 1430627471892634402816 31846829391768245501952 3983588776173750452224
866113856971367776256 248252160729616744448 30968050380805219811328 6044285689319840022528 692223770920808087552
7573580690359638294528 9101007377687362142208 1955390194577824546816 166391075187126501376 22100245926339980296192
764920111613112102158336 124043856915552026624 44805980211757703168 3627007715769740288 61389016311788738707456
13112516742467949690880 94884809861685116928 801059770680320743964672 157224318442758310199296 31293833668385783808
11555754401565763436544 172365666841357325434880 21768001404046000128 194475920421692653961216 38743022789155662856192
6602454186733334429696 17221507718522876198912 248450121409532167979008 11563944070083466986782720 6672960851041914454016
2027417159433780723712 381113561727230912 23422624314564028661760 6137313693273105104896 166005570129009934598144
3247714452974942027776 12524116339203498643030016 2469051906339450113753088 1163663790892530401280 2759731561839806906368
168387105004987688681472 2618850603783820897419264 736272542369695399936 1499341999017473343488 2924367471503196538535936
578297061225210778222592 7516173675872073547776 110944995564534343139328 10756944099200546182791168 2677224683690003005440
60754109644614041337856 2555055314942977906835456 390702655819652988928 2743476954974524014592 3692113358057618014208
886263775323132133376 32086507283038621696 13694980915659890753536 174376384997928380399616 23925682220647038976
201353014694454950363136 40584435720710143344640 1146337875658105028608 7508055552072901197824 159086804322762591567872
2579263833360408833425408 723847664185855705088 2875599967530845548314624 568162033932976521216000 1491790695281388158976
63101268825493769027584 2705443088881154300837888 456888537992338276352 40660732494109002956800 576383243956324212408320
263298162499380477952 40108992097825734000640 612566795659192486068224 166969955765618671616 684470342611877041799168
135419173732093765091328 108712948434028311085056 31889179465244551409565696 48095242575970889105408 8176843365994999045947392
8981596233617012424704 91576962175822660108288 23557830170923805704192 13075507135347708395520 637523210474098886967296
9623597297648532698693632 2128671062405005598261248 7940129182181131026432 241720402639985802477568 4743161201302886678528
48693418006640131571712 4001539063112617951232 55108117691175517814784 12785650030255357820928 14822274831847119650816
10694603057521809392926720 4864539834302240653312 159046973134890162192384 2279676898291524281827328 2509721387915698765824
157616260327615401820160 2421717815684589766574080 535156321266167743250432 4595399653162395631616 146922072794921619685376
978665898193533403136 11706858038475750375424 2797377627250499780608 755132412924647178240 8124992882978113716224
142960255183288375705600 31356600546757181440000 2455353778111156060160 33111396130131326009344 2361525978428756983808
35682470388677772050432 7984199533806529544192 4902630643179689345024 51207581528909162741760 2288274521482755817078784
5726469653575594147840 1733247173194297901056 43806624746183262208 151439066915956099907584 35044764984237679968256
1888880252961585627136 2313346392561832175861760 509639007253228853133312 801461764115149357056 35927165009580026494976
516198047895683917152256 432099362559943966720 548325400186033310531584 121171412777893825085440 22949495328647013203968
2039523741933305918914560 12589394819139613229056 505225729737072394108928 2807770890972588670976 32573460690583764860928
8131739173923264135168 1665945007557014454272 486733772182064742793216 113971707928098994388992 8211797088360597553152
112248538955360176701440 26797729680123890761728
""".split()
]

D_TABLE = [
    int(x)
    for x in """
100000000000000000000000000 492515374358211238276628480 118594683219102437874860032 101047777299674868635140096 85449413364506439958134784
10770615351675162606960640 189903758833972088817057792 31595200468848561287593984 26630313469843137502380032 75898289325134010493435904
4954101690609293494059008 218299577692237838917042176 3165920379952473399361536 2377657728618656891404288 41649617005381840501997568
35318939441595993762562048 23977292205583845092753408 2865460909340704838254592 53032314878277469475962880 8808971096277366240968704
7407345942483905382711296 75742061770935727636348928 2828185216069462267002880 253534544460037751555751936 1506297173339906825519104
1136878255344295035797504 53809805722900865331757056 45543690968306210826092544 2569465336941873899503616 314098164313314312585216
4775656158166252326486016 881275829584881334091776 706690341098712220041216 30120822246166769103273984 246369121031870457315328
3257753449820217975767040 67480069857624263674036224 11102541789752666361954304 9369587596920849610833920 22081053009279272844525568
1376991238902825602777088 63202342157851936985972736 870335537159700775698432 654934877224436878016512 12074034750657963772346368
10234227165777866193371136 6937105503108090239647744 810572608958589302734848 15341420604882283481006080 2543992902239598806040576
2139443806580841614671872 1732872019382859393400832 280150034936385725731438592 817931664005661166927872 621441262129484262277120
62217914666674133720367104 52757359525485736450064384 1182950421263975832354816 152409602024086905552896 2087841170593249912422400
407913657073571356213248 324855255741463571464192 38976984887988723011026944 206982285522850304491520 4359697206439784562556928
86966181505649319413284864 14342324605064269967392768 12099471196320291736256512 2404798638433915866447872 161465270686607990587392
6084206959100715765596160 95142298243205477433344 71538789161419419942912 1139043284578461833756672 948822179272721390632960
711950382902029238403072 80027165213078637772800 1471255150316290480013312 253984714636796746530816 209425882071330992422912
26765458186912165972148224 175900616535982045396992 1439444293757713600479232 77354541716728113461723136 58383680834065735352320
45691428761178306772992 968388525610907899789312 728108516389525125070848 14798640692022275188195328 12566701670471315247595520
8433876503037829521080320 31768186872844970360832 945618415537244275212288 18775788324565621097365504 3098611975511885746274304
2611991451298377825779712 22236980505167044567629824 797353887116950536978432 74173688215434486481944576 420275723537164655394816
317662044267232079380480 15726140984021439697911808 13315951282383573009563648 711522630663315675676672 87097128614862224621568
1321611413609496937758720 244344148216098467086336 196091565061271682285568 8814182714845174477881344 71885696858967827808256
942621122918986956144640 19761313226472923728969728 3246975554684198823395328 2741865254410187681300480 6445863184919917655752704
392617530149420100747264 18450773467596525083295744 248147266736020095238144 186972203604252282585088 3524351919886247825244160
2989066102487827200606208 2022096225118391382310912 233922723658960920903680 4477689674317403269365760 741385059674490585219072
623985318408722682216448 1108937291879211360845824 301263148373706363769978880 481806738294451956875264 368653002946383802531840
68518473717656550117474304 58224374426172545942159360 625499814139847830929408 83734043346508131074048 1056593721454828887998464
217187675065424849928192 172218745804935821000704 45099539349154797214236672 155167987078248659943424 5195031557944116458291200
100612481650640091904737280 16610473600555925496659968 14022881521398215025360896 1081954988400369295425536 76074133953214513414144
2640787870966568347238400 45450712140288521928704 34097642158617945702400 489878656892749465255936 405806494286646066806784
321874157860140353585152 36998572698097128833024 643547544758601746743296 114509227013258327621632 93825249831165502685184
34700796923518343729643520 151853430267597903888384 1951662427627619392421888 100093028482440245677129728 47296984230855482277888
37599411979774691639296 1293707583119467613257728 973230317408443273576448 19112675654408519425196032 16237403585909494923657216
10919200098005790345920512 28208593376672145735680 1237454153025166610792448 24292796126788437428666368 4010431032398365188947968
3381379123221197467156480 96081707330317414563840 7334879954793965912326144 48399000085890808676352 36654306418788013178880
1524131591975055304687616 1281379127418780817293312 77088272238233121718272 9565278274473913483264 139735610989415074103296
26473410030189578027008 21153895792246049996800 830078938060790119268352 9840900107252711555072 80371537564060767748096
1840794117123723363352576 302336150444044047089664 254090658783112491696128 659499162731407506145280 39800054026809802489856
1790783291733736186445824 24265821288562195169280 18307455979051122950144 340659700207301534154752 286669916628850768347136
201957122878859779244032 22622053493420756828160 434286671992246811754496 73170775613855315787776 61084990693405775364096
129237833426629686198272 795398941222981582454784 89976947274952734100422656 46911026656770858680320 36576013064936615837696
441968481631155095863296 333174441178824217460736 19090222835714374068338688 16185994004836979755188224 43928082675596410224640
6735474828004775952384 63930178262144911409152 15684389014402183987200 12309568074186724737024 788932932868288855146496
438765787741678534656 94561506283678005723136 1488991900511016149057536 270533404872416553861120 217709734840225312538624
10726258549522902802235392 21441638613641899016192 61307026919762251743232 1150806141447804683288576 24098847065561687308369920
3955234383212054208053248 3343951894240707464921088 7779302422918053838716928 24751021621939833667584 443002641595815535050752
22395700331303619409215488 7458865084180028456960 5979012389816004247552 289661758525584147742720 218059052539153039228928
4276925538921845910142976 3632636246550974222565376 2444676477012577116749824 4661101593730873294848 277478386278601490169856
5435019515820899940958208 897435669681711431548928 756526910797483863965696 486122800521097011789824 81508448794438457286983680
227425284149072592109568 172998096322187478695936 18077306549043408238804992 15338073530430479258353664 326376872370108358459392
42165231224897778221056 574713532330095268593664 112664701732383394627584 89753067887532246564864 11315285414558847501074432
59216038970402063515648 1259753760976091324874752 25276970064114232439341056 4163937881128196720558080 3515487007840406727557120
44276691003172234199040 1668850220042551597989888 26127145919857125490688 19644320462055692828672 312250530434927353135104
260203867428981651275776 195475108397760173309952 22002054581318489997312 403748981873275454881792 69775093995204807491584
57557013520277376598016 51168237644296730181632 412339596867529756114944 22507043968207408647372800 16717141351349952184320
13136386473349454233600 278488504687811780149248 209520298459690101112832 4303168440450738796101632 3657000383468349530570752
2450260704947116076695552 9307938852218608812032 273288746370888821112832 5462581157490883129507840 900392618119291998306304
759631432177428272775168 225448505732722809896960 21514831788257467135164416 118741409422348539396096 89815833616265414443008
4558070262604025724665856 3862410628438221169623040 201279080460054555525120 24613021824492280741888 374503854775670734323712
69165843052431270739968 55560550153760389726208 2555408650114382793015296 20412686800237491126272 272411800606724329570304
5736343694297971239682048 941529021735319405330432 795704491553342403641344 1865742896863012504731648 112254421415217328029696
5348602365019879949467648 71101793765863800700928 53614125279811970531328 1021118241575428526440448 866736387156680393097216
585247144322081061076992 67412707158767005859840 1297976658073043232358400 214643455625311658442752 180815426055132915171328
813082586965976421498880 357357314391588195939647488 333228589151530004774912 256636040106023088816128 82451066129468928997457920
70188137026691305786310656 401777267700687706259456 55330804351803267743744 655036830371039657590784 140488448533031806828544
111149882414387882360832 55742428539337852263071744 124979809749586411520000 6567304338775849616539648 124432582177848925442015232
20556773196092373196603392 17366645161106444967215104 45651077702236646670336 1479174103692532602896384 27432379216603161559040
20524972030395540307968 272880245759270530842624 224688911749921537785856 187301290335021435977728 21988386218937591791616
363169575221309669900288 66573557923100066054144 54265206766982702039040 129442622763826184978432 2630633936449619259031552
130190168111670743827218432 38365627735783203930112 30919193708225793884160 1727967147328105401548800 1300214818715303912931328
24826863836489300750368768 21104566037678452130185216 14203339667376581365465088 24534995383026838405120 1629166299173589981593600
31604074788893149884317696 5218947315518057069150208 4402003402344283754201088 49469589803437226196992 3514917082593119933825024
25041360508993033732096 18956293311165974446080 726081184813517824327680 608821554313798006865920 40417484327983840755712
4983451454794267361280 72972639524011592646656 13861985089823229083648 11063236046905015271424 390673508228361808248832
4989887459285523234816 36876108440898551939072 862542779669428828110848 141776072347310146715648 118921715834026362667008
20225273589427628670976 864410247902220330729472 12305817162537920102400 9270038212546883747840 163844143864232607219712
137344601954439628062720 99734914133078466101248 11240293987209871097856 210242722138688761888768 36024615922997611462656
29948483510261073838080 126989342089838061420544 1221218087043260592685056 130934457404523522815950848 43881496983185423073280
34555693348711705870336 671501597943661508689920 506499862781653638184960 27745652606406431762022400 23535539517472446741479424
38855882843567117303808 6099078318264563007488 54778818427560967274496 14056888908582695731200 11067978564569070043136
1183129057879854266974208 529217772171303518208 142478272745306557775872 2226746878256089749520384 405865452266189481836544
326555473402861551878144 15562835315002001896505344 21912548020311881154560 97575780286752819773440 1668888722034425417695232
34993278733343805696638976 5739924043727571098009600 4855287283522461885267968 24932133406831017984000 655000988258804906852352
32575108639604061060988928 7177420616364306989056 5830811808446040506368 425138169905550995750912 320211359733313559330816
6216003666506109289496576 5281880310738775399464960 3554990722083675260846080 4779252672089933479936 405361169770064782557184
7905393006974780412264448 1305132479610980092870656 1100615730337173475426304 64498563570193666146304 8878941149674505238478848
29285838136776308293632 22331505829456530898944 1937778878405465325174784 1638993794961794872115200 5283000540974927577088
69992306093405037920256 13979636112078829256704 11116271313292422545408 8333149747946854547456 124825524316051240648704
2634333269086946849718272 433203054570919218380800 365265642775404630507520 5228807120345735626752 191694665714135115759616
3102133032795130822656 2331901150134559047680 35748220685751962042368 29706923481089271922688 22845586749991304560640
2578366369479476641792 46506397840986746126336 8136250067333570101248 6691836393220950982656 7603200506489401769984
37126613932825622085632 2260768065936940423184384 2444593293229128417280 1928143607303745306624 25691398287805223272448
19358424390235729166336 432750250935871581716480 367332362361924516577280 246022805915614809423872 1393079595123557269504
26179962039496144322560 547698526662254321991680 90080444355776857767936 75961403406261480849408 25208928107361915109376
2281699805639808361955328 12898001717389787398144 9778619189953424261120 479728944289430032613376 405329874979866718240768
21243207790055538032640 2610091421704935964672 39064823673354067116032 7307473481421725630464 5862699937546841882624
266818764392436695302144 2482724273422844559360 27132539600938203086848 596109339719065959137280 97768669255221110636544
82480578489701049040896 11855420709297109073920 563521097465270995255296 7409359833308889874432 5595232857950672388096
107423307318165755658240 90892605071419739471872 62485581009433204359168 7053544821024650952704 136762212981790348410880
22798953259662688911360 19146236546976204193792 103156923062336551387136 533090307589417381920768 111900945546131547046805504
37958074186567637794816 29633677639179502092288 260209151254771315769344 197234809203427974840320 24827691734095930058604544
21086154647610486071230464 5726820744225864286208 58204378375080625831936 13833815076649469739008 10901375520545246806016
83587615752652750848 49623195197054379884544 699884231628508278816768 134477295466640784228352 107337772968606324228096
17818078141731276062720 59484671471166615977984 1737614134932159747588096 34818269598059534537981952 5731211760249724488122368
4842900459481451175346176 3647254789021310648320 93871136730554495401984 2238248765703858946048 1661433994728314765312
16904103866694323142656 13632825416818121244672 13501344267797117534208 1710751531043243950080 23713746618242786394112
4796243483794745589760 3849068233675160682496 464392270378096787456 54386564938467880468480 2125256608988974981054464
108354947037662396416 94175711564529352704 32188727208583129726976 24215039957062431801344 398280904437972863025152
332671975095152205103104 245725508014840702042112 94994905189001461760 27366248299516496183296 513058324754925352910848
87809476512732936142848 72615849620191926288384 18533357416827037155328 48083780123086351761408 570231662075688114978816
31102840529456443605123072 5244356096348751134720 4282107101040200384512 16431237766997449113600 12772833163189774450688
385167304009888884064256 289892468731112855699456 5942159645249966207664128 5054254163158738327830528 3381637013448456979611648
3575797536356129308672 8564047970417060610048 377879541318641787076608 7549930593539437738590208 1243458288033610080452608
1049934128586312030093312 21267231688390525059072 281735463211374655569920 29565417144465205395193856 7177816310746770833408
5679725289596081143808 153082947726985626910720 115562529974972548382720 6263227755605890508521472 5312645102272237071761408
6172416720910518583296 981111898429657055232 8546800983183490809856 2248756601437033332736 1773435936779899502592
95943889152767148032 32256874567902974443520 500804497158448122691584 91585344614838524968960 73671669048805861359616
3513166484665038310211584 3735364639976868806656 23390948961743668248576 375651042894887570636800 7899377709569405039411200
1295476323814777043288064 1095841806453604131799040 4222994332892157968384 148708548715327675957248 7352437776642596994547712
1190504060759948394496 973172789696843743232 95990916293644240551936 72333598429804712951808 1402984314611748095131648
1192120240762301230088192 802509788701151161483264 815823823997304569856 91592141303745414692864 1784282631153192550793216
294579158422055775371264 248418983177373819600896 336750876835284430880768 95097364481008135930118144 145274547069370335494144
111269481301816287166464 21602116101621092722933760 18368119001221949745528832 25142764480339323650048 315466541209207615520768
65098238554180578967552 51626314532453716328448 47720054976422604701696 1632820507976202891296768 31722719242754057681502208
5232505604429075309395968 4420492351519525638766592 22681749801429500952576 784611495652573682073600 13558201608584556445696
10169273986898603278336 145492053809684769931264 120510049125450035232768 95848560539788355043328 11039684839905932869632
191313255641734679887872 34111510654207739822080 27950320103922084085760 47045268850497976008704 610261724752579947134976
31540456228781344688177152 14508888687573003665408 11567040652684621250560 405324714504012007735296 305051926798940697001984
6019019268115253432418304 5117240103652792654102528 3436360809197927000965120 8775086246152625979392 388688501591241310339072
7654916941522325951479808 1262555302726816902414336 1065311885349190700630016 28400899188992489029632 2172855172028827923644416
14325809280594430918656 10848585658782309154816 451343613679070129160192 379577597757610115727360 2834213958772936671232
41415937739653770117120 7845170545609649684480 6269472216838803816448 2899134014153438527488 23804509822814343135232
545237482995971979739136 89519767236512439074816 75260649760399739060224 11802936296311221125120 530817733631813550604288
7202825832578342191104 5433953311054427586560 100933235409725566222336 84957817610669878411264 59895379151676344631296
6715498056860245688320 128761582948608395706368 21707480514043031060480 18126421682328436736000 40761589960008213200896
246158819644870842384384 28392343306301988860329984 14607363149111446470656 11420236472745396797440 137355214375434781196288
103554068916634629701632 6019762652640794271285248 5107675157375265850523648 2081334148750065270784 19510965255215926738944
4836062893141478342656 3799247957808470032384 146907497373639999488 29439722701809841602560 465271621682043876802560
84382013582068986937344 67957501224245381824512 6834252923972061495296 18749302330947415310336 362559183520798347362304
7606782848562781195599872 1247403137961158147833856 1055398575838751468027904 7857317449133397639168 138474606400282977894400
7065275030592815858974720 2338295873353618030592 1881453258466706849792 90803235346459356299264 68383689061382693584896
1348458203023321860145152 1146186358043098981859328 770184069289157085626368 1487045102515496681472 87227034425775351660544
1714619182888585529393152 282844872032050084839424 238619006062364968615936 148629090471290704232448 25636935764238925052248064
69470114103804257370112 52867696547885265977344 5681591937780415304040448 4824004301489274320060416 12884132428494170750976
175763096290308602724352 34441810466145830961152 27452654633696213598208 18154439091248819077120 395456376545373763665920
7950907307236374765109248 1308666259392915008651264 1105667562037837622673408 13529944642634419011584 511972571722480879665152
7990440191097322864640 6008665361640005304320 95765036634382287241216 79855109971432685174784 6741489933100997672960
123865037074315677270016 21391864385740361170944 17658117624344283709440 15725443056492647284736 129001053048844731809792
7083387663015099508981760 5110985257898302504960 4022366389143578083328 87257620603698296127488 65677997787838918164480
1353441230557276012544000 1151050561042545108844544 2867158364922179485696 85801255773490244485120 1719210770713768510881792
283126198185816364154880 239041843780689460199424 69679418115011725230080 6761189727285951068110848 36767246910837894414336
27819665315169587691520 1431562019265773572194304 1213963584216249755762688 7633018606946185379840 116469887604665150865408
21478909317083788476416 17266948693925176541184 6283025968629111848960 85526185982553996918784 1803660425445471386861568
295798094411942443614208 250169464162806824697856 34990110034601049063424 1680640188355774324408320 22209425270082778431488
16754358098528332414976 320673912485003325865984 272397621997427811680256 183646169747882491510784 21118679513771215421440
407860094977983226314752 67383176186349471399936 56807550395478790111232 742804297045593424920576 515372110985496788931182592
291567732486083461513216 225852461487192386043904 120015621988347787140399104 102297955017390928714268672 46890571436025832275968
527788190570613273788416 117276652488721635999744 92691662548845251788800 121525028074753177419776 9874773521202615079141376
184166296379703955587858432 30440531777742093779206144 25729568692382769682055168 36240126646758347374592 1109021548091656628076544
21829325628153886932992 16289960390691030827008 203928247694197126070272 166926633431096063164416 17378090130878884741120
274147104927332356325376 51653083580572635234304 41935041162448495181824 129654763169963772477440 4104007555250605921402880
198008281816416674365046784 36989122341586799165440 30153350849079917150208 2678957917504801035255808 2015921172768022134259712
37727512323806753036697600 32084880359733663518162944 24934521904324556095488 2502125433124099870162944 48076840425664212042252288
7941496552423636936425472 6700153190462528893747200 35628948241717001191424 2371460309222138407026688 18051094979123919978496
13653838915192349523968 487865326568170820993024 407776889924222858559488 3603292401858164817920 52466478104290334343168
10030729811893979971584 7989514011198838800384 3573222171814272172032 23953078893163503943680 571375714477258041196544
94052841140455846445056 78693262347382145679360 14473342965502940545024 587807921217265496752128 8780138638758639566848
6601307280666458587136 111137049199386090799104 92753622875856642768896 7895556106536357986304 143442318880686825537536
25037297136499041501184 20728847603625506111488 134981020482503933165568 2028992393131892477526016 209231554787516112797958144
44840216552075035672576 35626226008715119558656 1108300188748380209414144 836266043035381978365952 44311746809906325591425024
37602461488594963251855360 6073461174195406766080 52058801723264863305728 13893826949310276698112 10978597930822656851968
643855339751096975360 234180244789631855362048 3640638924132060133064704 664899780699291677360128 534889896169182339268608
23973968656446768807936 165345149325247497895936 2668174304808832583335936 55862470399339769079267328 9160508807738549067579392
7751570806646912336265216 26982535182776537186304 1062937326016063755780096 52069759323362268058484736 7489374279398874677248
6154712555221385478144 686145222071807348047872 516925265635521339588608 9930354583309844802961408 8440899617635990677487616
5241549036768647446528 651387442626286028062720 12637369193153643849711616 2086397177252298205691904 1759913373843100499181568
39688360142120991850496 5101435827272664014127104 13764493071517143269376 936167397803520818151424 3263857836986099826688
43326878033855893209088 8657971901547809865728 6883447376328982003712 5108587774297310756864 69702383372420652204032
1492386981001938943868928 245400740943867328593920 206753538245486387920896 3269036194263121002496 119819387428771561734144
1934359882392687869952 1454132746453194113024 22370255924392900952064 18566142254899661897728 1611208783178307731456
29069001757055642501120 5098146726171713208320 4190085894124214419456 4609211760312031117312 20150465360418868035584
1261299911655468744835072 1480527870972389228544 1168187921387383554048 14035608148368670326784 10581126169235195691008
241544742296384746553344 204889354628848941006848 844892126070574546944 14422042927916940001280 305389513903697066721280
50217903356118367731712 42325721052939519262720 15382218865494363996160 1321413996845354115399680 7844500449679359606784
5946096054745890291712 276848985442997564866560 233459970653774854225920 1583671174196375322624 23562391773121748140032
4433229328374155968512 3551426920432876388352 1525589386188521734144 15280127085330741329920 340917341578246376914944
55940829696914674941952 47129037684634397179904 7077782268076837830656 327015390169948842098688 4402564858224999661568
3322058999249866063872 62242531338938719666176 52528700287402056351744 4152334153084956573696 79478522970435481501696
13385031956796874424320 11210734102334769463296 126558342814196633174016 1006383648066949450039296 199892421270222788857167872
35260634276508790161408 369991983668108957057024 37649599033957204040351744 6596175379374226276352 63959263465492566769664
15763243747224143790080 12441362491539418251264 129165537119733727232 92529925687986779848704 1297296231112366220115968
250056561487035716599808 199557546790714882392064 22709606638419976388608 114040958234863815622656 3097240868255790058700800
62120677373496991709921280 10220202535379408632414208 8639925647522647064444928 3999364939550481711104 97842316672580292968448
2455183515772057026560 1816920586720593838080 17587738022647894638592 14093188747436100681728 1893039581608504197120
24951498372897170259968 5211698352839184089088 4175851275794963234816 695436489672369504256 100272136003980542083072
3896523468140036214489088 158564512710635814912 139267348790705848320 59385862297241882984448 44677704054771447496704
729541133493021458825216 609391028673402787332096 143108069997008863232 50367222521096516403200 941073730583013294604288
161280058299260185083904 133361740436437062385664 23577507966271417745408 93825660499728116219904 1013777658933621001551872
55410005152371290291568640 6454521899970066382848 5327240911474774769664 31885155736725160460288 24815740270326082174976
684970160384692293992448 515667696843341774716928 10581653846840904983248896 9004603486149839650029568 4603044054183124664320
16755520796694249734144 672714160143202716221440 13450258034847452489580544 2214134123706202321846272 1870389816879515476951040
26732932631504978182144 512294766716672490340352 52773411579719354012401664 8701276148946991841280 6944780197569810661376
209088473673174253305856 11172736524885806867808256 9480899092214720975863808 1161577297184176734208 9678615757604742234112
2645046358629518147584 2093836322177643708416 134838633936447963136 58139946294730712678400 899507437650111386091520
164727073255498274832384 132521247770599986561024 4817084982241724989440 43236818360439077339136 669686505888025531121664
14092735724447200970801152 2310087897399013899501568 1954931431893568547979264 5392730114955565596672 267010588636368984866816
13122016752997490004852736 1470103823723635933184 1214985671820028411904 171764292860609747222528 129482223994346789666816
2502728728682470158893056 2127429220201370874806272 1054253009426355453952 163746606925565533356032 3184498657984114849742848
525591791423048451620864 443400136707343522988032 51621936720737099317248 11944856900807935538495488 16756159432443002093568
2274887283860808415576064 3716371183998910070784 45644049709873533812736 9555908829374006165504 7572510507287855497216
7558289371043883646976 192132637469721053102080 3857606699715982031585280 634977176818584974786560 536453677691294583881728
3234984221113383911424 109500364014906427572224 1939134563131357134848 1453518172995498541056 20260688984913465049088
16748009601597198827520 1570037650617972031488 26768324799708432171008 4822215273829234638848 3944228660367910240256
7602772551989640298496 67587062613233094361088 3726326059305968640983040 2309834083783159316480 1848839535533048201216
45598181125872370581504 34359953531280103047168 711185604770633869164544 604767332850236699705344 1426875376695263100928
44653582929931129585664 903659939640363771232256 148716603874499503325184 125560266748358102614016 3832667951625087221760
286692800404793564594176 1465400356069069291520 49891031785398360604672 383444070394994753536 5617275710435463528448
1065065040622092156928 851132660319650185216 390608767416983879680 3072216694785232601088 71281519336930360164352
11703189338807034970112 9832210630814923227136 1583040041557883355136 70178722796023347937280 965433256697436438528
728291197324640649216 13323943451168274907136 11198454921965581893632 894517081420573573120 17040492208481653227520
2891216305584514007040 2410535853048047075328 6928787824477242130432 24575051260402509807616 3236482766284159017025536
1923592479957235531776 10580761610754354839552 581363260009907121815552 347059221668456235008 3209553594966130294784
804164216507508588544 632162531424669401088 26187088570978533376 3035679382327645962240 48990385934149393317888
8813800237363170902016 7115529627758965555200 1172445906863164358656 1750433155488620478464 40667652641353690513408
866617125033403870085120 141901233167862543155200 120126995316189406691328 1343619443476655767552 14789946619079409270784
802134121681347011411968 395817961918116397056 319388553347534618624 9872635004464203300864 7442154967371734843392
153063536549899479810048 130178086157124357849088 255300684436350631936 9654947966458066370560 194543892557857699135488
32018450031316171751424 27036017502462492540928 19211933834399885295616 3118883804397948616310784 6697865539120639508480
581968042554111987548160 1601153868502676537344 21465006942838843244544 4257905831890701516800 3392065632261596250112
2455649588686932672512 46055086586902593142784 949944291796814319845376 156129143298359168073728 131895831520508498673664
1630034097817079513088 60982196676619575230464 725871503206579044352 11389390975787398594560 9485707125347208658944
811860927099119075328 14779181161241945047040 2571026761113593708544 2120012881870634876928 2204845954814525833216
14410655628180263534592 835875666358777759662080 700429619272191180800 554448162277976571904 7440358315157271609344
159712707254188316295168 135824602639969940406272 406080251407171715072 9876509292733768138752 202702810130432108003328
33324509221982300012544 28144513032270869692416 8453456437696888045568 814327348138963678265344 3336668263896131305472
145521301723833094373376 905354174943398068224 13751536714157146505216 2549086279522093367296 2049508346317472268288
793967037461124874240 9991767296222481612800 215393026699862990651392 35289899111486070980608 29836300203400779268096
4178315344399514468352 201923767548298513088512 2641939282647639916544 1995273414535841579008 38485256763921645174784
32655991528937800859648 2524428282842962198528 49016631533872175120384 8131126099446285205504 6848268215173676793856
101048152421212228681728 456999618328440252399616 166049906932927179064868864 28944164926723077439488 155605873800780862980096
32103047986492142816067584 5624329722868598308864 57478177117745646141440 13677789089777584177152 10796071465375609389056
22691787175889190912 36110786711024669032448 467407078635830677340160 94509142889159335084032 75035126212524356141056
17894198516094125211648 61128360379475329810432 2860617152539953467490304 55512683482855176633581568 9151324661727556580409344
7736150469146962384912384 3812694148350954438656 102434147633183183601664 1714068528564678426624 18673486911370208215040
15070693662004145553408 1813668314224770678784 25754556519039729926144 5166963657187405070336 4159257324520520810496
111368582094279180288 33875452720171066589184 1209677827886780650618880 24505662876169756672 21864897560263532544
15212944997976475959296 224644987009787343405056 186579722742093622280192 23121498112837070848 16589616509145847955456
294112295625590134800384 51801267372103756152832 42546350645251317694464 19378229002799801171968 58487492388016783097856
1070987355889730014150656 55299909965523337030402048 5293459982840442650624 4373304897404053487616 14747799134807078731776
535385196526872869994496 10547118905752340232404992 8972700833611669129134080 3785571149545059909632 10749522151669135048704
681941133865939539853312 13422542482248795439497216 2212563928291442807537664 1868046873136820136181760 2902019244262290882560
157166029247275268571136 1116724046350148304896 26365200084136775122944 299084162891823972352 4301463769644978405376
834115270063636348928 660818889534257889280 282673827837911498752 1393834583177722068992 35414975730961367433216
5863616185048807505920 4861422336681300721664 1162622312716650938368 40115196790400861863936 523438758856401879040
7518221684535149461504 6183703225304079138816 600035945922969731072 9900059336262977323008 1831157401764653694976
1496890028399423651840 556072101252812963840 44079628220732155101184 3508362621551274329374720 130908299516149448704
16932886246180385718272 614373404695231964643328 19139507234575589376 128130156904157724672 42215872784820215808
34057079618729230336 3994437737380699648 4430975657185317486592 65055629839347384057856 12277271288178190319616
9819654251402418454528 107215725035642028032 4448504006284825591808 38897583932819590086656 885756476178471401291776
145309693442537866395648 122303496785638283280384 117393206596971642880 18555420380324245274624 855320573512154353762304
28697699348824248320 24623478510906564608 8595239894793698934784 162710651852518470975488 137192706820709780815872
23753559599684173824 10693117245116334997504 207302757976164188291072 34750693277298270928896 29069827778560766509056
20078889709346274410496 47281907857077200486400 432551374705489713561600 49930709724984994183512064 5166932676219988082688
13648956399425448574976 182128392469482947215360 8984081364158707633487872 854328129632135806976 6997935486510280212480
1940733031753757753344 1538306650340655628288 413716806769569280 2564353240674134917120 24956181685906628935680
6000538724494923005952 4703565176394725982208 104169406443585814528 143391791389534846976 51797588868106144448512
819063997383848935555072 148455201675242341662720 119608620857500763160576 3650258384487206354944 7679661619031427776512
32858975700076432719872 638020110700868670586880 13381108954515955846742016 2193014309235869341450240 1856600303930944876707840
4072417178271601393664 8936316092739228794880 243521113384242772967424 12428101178963698923864064 1097667941074278023168
910576058990772879360 2757157420908906283008 2195548073723780661248 120309272380169355526144 2370699338499230869225472
2016353072914934792192000 799262610464004374528 1666767621070045052928 153468222849292896829440 3016306623000303305228288
497279559925671684734976 419777117351887859875840 21488744819019378327552 231458431573889545928704 44809552611427261584769024
5908116278538727849984 84360494234157939949568 8437606063027807317917696 1088998026666865328128 10321118697799150469120
2589205158729029255168 2044959501934779957248 23760346614952652800 20953190548350628265984 291751859218165677424640
56468317515687091240960 45053549218822040322048 3917072392964267835392 26783621140435504726016 693034815489722533543936
13918691690292429547634688 2289578139783434579476480 1935693530958564759175168 644671594423918788608 15352981629027785637888
292462822935399661568 2201336451055018835968 306497356022756868096 3935455983389575741440 836072811283461177344
669297350303617777664 126744305734777716736 22499292094345829679104 869390720420915556909056 25285784543860752384
10022791621939952615424 135877879521212140355584 26127938024235560960 11287042736164375101440 210069726676262932447232
36066385592285283745792 29814466924605259907072 4064202400716932251648 22413915879571795738624 226344123152303248113664
12414449002485505473904640 909995027403158323200 5869851435635043205120 115240445214955736662016 2017526095010088076967936
797176402154780622848 4027673632991046270976 150499177042958666956800 3013418017948164704698368 495971607261957666635776
419010118261303909810176 4585439291608918917120 115764467205044919336960 11823036191262731310989312 1177612014611670237184
47030991982289630527488 2123859582960727264067584 194225782241320435712 1585405961319137935360 440969564558275248128
349646851926636822528 24106252592367472640 13039368992410164002816 201236073653010478137344 36898865263284645265408
29685352048977820778496 834781566038026747904 9919047181936512466944 149867677529080919490560 3157127948272926300569600
517448771494531762749440 437926343879901480747008 930916217587458637824 59971420140371001212928 2939455475423824857530368
250344149460571029504 207833298336569262080 29019630203461022253056 560603595951296267419648 476563957557005912113152
182842561758688247808 36702958798629119197184 713363209114082040872960 117732644888441090211840 99328303314539011637248
287933307831174001852416 132082417374845040332898304 90405945843766320431104 25927864436237325096189952 19399197140322659336192
228287532653532992765952 49171038691856436166656 38904822787464105033728 44685489106758689357824 2419434973741088824623104
45935771291643464095105024 7583144364912465401610240 6410273073663153411194880 15899565484227784867840 512432726295561870770176
7147571860630360031232 77782907192144440590336 7659663421101471432704 125899985537727304040448 23144757094055189413888
18861710756668562735104 46488330738052368433152 965571281288238022524928 48013915541957236540571648 11048245129458344787968
477949910758366747033600 7784126072758033071472640 8836602292564192657408 599701260255373943635968 11655664080569481797042176
1923339962585643634130944 1623293245690731676303360 17095588896670937513984 1210880579102696074641408 6553178608601634177024
209665325048851337314304 1723864662977133936640 25221903076299403952128 4794084604609370783744 3825639936187553546240
1721690977417371844608 12683121662710985523200 296893297527606111895552 48797377145620301611008 40931903655113956261888
6997316281098709237760 298001313939268606885888 3206907423370153295872 47328460650719184158720 3886585669964864159744
72503921600354452504576 12441815006302565302272 10342259756962739650560 46015208860362330865664 445193531118207998361600
48256243187808497244831744 12438688732808025735168 185116764844396721995776 8674791430804890214989824 2179636170727263043584
19401016177261493092352 5016784677883009302528 3953541037655546396672 198102076211760955392 52131811292082346131456
816443241911805737435136 148633902564409920716800 119655023148467371376640 7991781311730965020672 35321548006803871105024
614741223926149817565184 12900227052454516583563264 2114602225939403956551680 1789813235127398948667392 9070021328114245697536
240153675074967712038912 12004838873002025601204224 2109160813384085536768 117628977686779682357248 1946742439654221355679744
1744050075313731272704 149112350265293414596608 2913424158431284329185280 480634621379127782932480 405575796396564095696896
22062670787920537845760 3047318548886696375615488 7647869925764782620672 562513483832751927853056 1811196815572482654208
24015271934123443224576 3812419302062843494400 2843560769808905011200 42839809171912872951808 904068571029982591057920
125354635313963102896128 1795289445731822731264 65839570504561251581952 800649413093698174976 10203395120502530899968
885333488688603463680 15972523590581015805952 2794136444118339420160 2298364943152075505664 2590870077528704811008
12737945261425328914432 775742193491370634641408 657694427071281496064 6642053949000082522112 126046982255699348684800
474425406138014498816 8983940410090708795392 187936330320059010383872 30902221014158872150016 26065387745481232220160
8655786546553343180800 783709859447060572405760 3360750341505676738560 139206055214390909599744 897768400232345370624
13438014231371950587904 2513583770811980316672 2016713175708889513984 850123173318016106496 9315207202081755627520
204684243239253114355712 33563338676988001910784 28320888610940461776896 4076910339095391633408 193622442447835999764480
1924879561725733502976 31224991406848712114176 2426246923917854769152 46997845151628226723840 7838331251759684517888
6583368217588812218368 38164142011637752135680 191860761678542901608448 41312266633474673465098240 10869835281922443444224
71274116146748683452416 7784845977407187333414912 2082349386098218369024 20912206967830137012224 3955514195009996324864
33283928021858107392 17983177309669772230656 254508992057913634717696 38968082110530724036608 6665430859102711447552
21219807481095750942720 640971576387755034279936 12855322785323020651069440 1787962132696060066267136 1310377501739576721408
33332069928546871541760 596481441491490570240 4832253762818062417920 616172376537672581120 8438674597071328116736
1720027551581105815552 1380006342516334133248 182644560506329694208 19750871646070921756672 775623870447841653555200
36850039926436114432 8805618142364721741824 121455242744615644692480 37453245552669024256 9962299115931969781760
187218740845571555196928 32002718019240526348288 26482727311258683441152 6927782367016649752576 17081163836448030326784
209937451544445299195904 11485120904965182164303872 1589909559290761838592 4553259250485152972800 106837601232077849624576
1866503135659542620143616 1341501406992914186240 3035414179602853527552 139385632085430316826624 2787998372705835862196224
458860944350378228449280 387690067572263265239040 7921488945583540404224 102609169749186183168000 10910340571915442242715648
2098478177208276877312 42230312871872102924288 1960724248593175515496448 359188959074528133120 3091925200006372392960
821902059734639443968 648940610816918421504 37018122320155410432 11807768145552516055040 183798689101368638046208
27013754237082394427392 1402082266431690637312 8438940067645288873984 138584142104977985241088 2915996383988731571339264
477898030443573012332544 404507939041345374519296 1580320136202335813632 54554394945431627890688 2713139507811418005045248
361696004023833788416 26599100412866167046144 439962161282262448996352 306419272139218550784 33730321969628235956224
658438501939628570836992 108624144839026292031488 91662005299963597160448 119863777586247131725824 34983819542283692864962560
39574876601969616617472 6756631381514501490737152 8939142980919176986624 112143009997833363259392 18360336152019844726784
17024435713682649907200 599938197922512979886080 11668313762201934520909824 1625847029015932383002624 8065296987253729394688
279392001817557925363712 3616999026225043734528 42921578529032442478592 3930224086566186778624 68125452479890590793728
12144338984539592327168 9954686215882222338048 16807207195750900432896 223737090457974308077568 11600262988327721298296832
4123512779229767925760 111961610431920454238208 1882234268964322071805952 3138967706714955579392 142788875803260151136256
2815485157212346143211520 464053602417346527363072 391796502934005221425152 10094614396036420993024 776571590470572546457600
3860580079387555659776 135700334668307048169472 1009401033098963320832 14758520660136311128064 2233485552830806228992
1027509723552691650560 8520066656961758756864 195001595362716285927424 26917770835548126052352 4208787451686898106368
189734961602682830192640 1939788290157270269952 30372368161310844649472 2399511694874865827840 46026940765729774895104
7756283063469223182336 6479853521807209398272 14612525976005977833472 89815415424641759444992 10448528864290100375191552
4079220718390743662592 37864595716670163517440 1879816367379868387639296 740726106066257313792 6915553211547005222912
1351968792198057558016 53856892474460463104 10774108420863946653696 170568654179284866301952 24900474577110270214144
2459277512433501470720 6799287405288734326784 133373282355676736126976 2799990447249758745526272 388469586795955165855744
2823138424492641484800 50758072496809450668032 2600015177700343187243008 673783482507925651456 25103938696973792575488
421838109330770816401408 535301118564605624320 32055638043910572343296 630997930040954672119808 104017501179292283830272
87807716018088627404800 53486128710004882014208 9419167213487596559663104 19055472696796878209024 1772561664129443863461888
4650770064165469421568 63575405274814773985280 9921660246030674821120 6516778392699340324864 145242478349846849781760
2922017759594580434485248 406326426590576837132288 4892848416170574872576 185826469892252411887616 2174501122532332797952
28995037960541306880000 2442730266415565111296 44954173721596603138048 6406426326421430337536 5638102148031289753600
47309606742252188598272 2603970380633704230813696 1441606152776530526208 24107950028235183489024 423179205361239695818752
1028253547211191877632 31516061319901319528448 632035393182365210640384 87875104103444307247104 25311095131155822804992
2483504509433190578913280 10128981599860786462720 445979170435160594186240 2783087826704017129472 42557359712275905118208
6304747600495824076800 2269402160698805977088 31414774160186333462528 662768990115117918060544 91924726946885506433024
12789043997924808196096 617342522484414799151104 6135618236612929912832 100071706134455802396672 7744686823069709238272
149822442553834188308480 24734611403966022418432 20865725376789867397120 1960455614128300339757056 2201066977549617608502804480
578501212610022588022784 439844484302634796539969536 116490755029093918441472 1255242626134824991064064 227503595563017520021504
336280712698970368901120 43300241357376405356150784 799109909493660162352742400 111718920789656448792526848 85627891105978218708992
2490100537166583398662144 38424095666969757351936 371847621392279843897344 40990258081743549497344 619558381751075891838976
96995998784654898364416 365669750610399477104640 18372772996510312170520576 872206914283572358763511808 83219318256398625669120
8989680549371065453772800 141304979030174811650260992 71137548748912351772672 11097164908782581935243264 211811779173698775352868864
29530504604188693122514944 78404752010611527778304 4906457726359403891785728 29989294705974651650048 838125585202901818540032
7935268963142624870400 114424656210849834205184 17530800478104433197056 7849621261633262190592 47857710424887547396096
1163259421308175488385024 160048931306945195802624 31771848108815293612032 1226327125419254039445504 14412678619647675727872
192236756611691651792896 17064542166280015183872 300363652549655656398848 44106614762764213682176 393808357898418640650240
9375210227148197017419776 944352027597992873118662656 101377043775895023648768 3850291201731811545710592 169728620252332104158806016
16777862619415244177408 138032119640916813152256 30270008332540784410624 2074279443489867169792 1075899036053337957990400
16669341466217652808581120 2451662381336866399977472 71547408016789297168384 771769920180719865298944 12061587312737148519579648
252043707892043102988271616 34978062653508830248304640 79827641965600110018560 4848694007477113949519872 235109906461090710942646272
17841859783832373297152 2350216940486964902100992 38109898477541424067772416 15672703455975023050752 2953349442221604379557888
57067028494249699150135296 7949113868211778356248576 27164523937865610035200 1710538924103950734983168 6441012297483634606080
85232723678090655432704 13579376186878624530432 10097510096472715034624 124513629601981834199040 2706045497789757358342144
374567629387901784031232 6496589017121411825664 235840666216266242981888 2880102319270492897280 36497902262577837113344
3188986155316442300416 57241986864556057559040 8283117114841978896384 9043215983655014891520 35044776578149683036160
2256670530024926972215296 2290470045007592816640 18532661408620842319872 366444160493690078363648 1658481179512977227776
25456589825091152379904 546017511125782091530240 75620196531604677459968 30295836944556166742016 2452678945999881135718400
11653310463436728041472 430854799169187487940608 3096863418457077579776 45629162550689424998400 6919111987963137884160
3031032690454933012480 27542565159879516880896 624641181678953534849024 86270873493178375208960 13666235098018151923712
608950316584609773518848 6370344832856496275456 97359746854693839568896 7892800058095622422528 148297665014572469190656
21130553950426741342208 106887175838625458814976 1798958696746191585017856 177889834081640740917608448 19427157591777028866048
180422744766817685733376 36393110363875634577408 474968914617224331264 448825224522757197266944 6274302503906318508621824
966411216943082933059584 72894826795789438681088 559357979902727417757696 14644486318007690962403328 293474865948675846369705984
40819498794628039879688192 11287160801152263520256 263297152494602339483648 5112849560429427425280 37636119390812062613504
5394254968811613585408 67773540067345447256064 11697088157787634008064 2490356181568012156928 484133551177121352646656
18751284066221338598047744 493199833767173357568 215714460862842790739968 2931442776787850039918592 515167084498267013120
242919602448502127329280 4529690574067464587444224 642276974151246731542528 75493355007358802067456 463297847753757312417792
4792970494681170623594496 261604985337657111212982272 16737373649009737990144 122362850395663733096448 2437107818036099163357184
42515891449657139138658304 14884294779389165436928 82804602821401370427392 3179231631004036239458304 63506124798538849307328512
8831659058137931049861120 84764853420979266781184 249408170539070787531309056 21510484188546532900864 998278366120226769076224
44809328276111796627046400 3496828196680275329024 27982281266315015487488 6295940405295167045632 465915631298879094784
277103100847262697259008 4276858528565525741568000 630617542021797864538112 15597010313030609666048 208668418548143807791104
3166906424310254220083200 66595112152605379910434816 9238418632679688287289344 17318618320478970839040 1268898774547635753713664
62025976594887622680117248 3828130898917331042304 614046934483485476257792 10056001387873507286712320 3419267683829809676288
775694461582727725449216 15053708128868913324752896 2096276719739810007220224 27818181716187289747456 3482439208113117727817728
6176264550113192443904 75944563543221303508992 12599679019415806935040 12517819248382639603712 289084706055065023021056
5868394018872528220454912 815534873257227422007296 5400542169340525412352 182986306885007569846272 2425013585936086204416
27989197487361222508544 2621916439660214091776 44730837539604555366400 6595836203421822615552 12550328625365822472192
99672500530941507141632 5610580624285895560790016 3052051399726797946880 50950976727638635184128 910556250614421851734016
2355511355712135757824 66607670118193769218048 1360153861069632486506496 188889669065877911240704 2477087356926307598336
84181226273236181843968 646529378386097733632 9445687909940925038592 1434278018136992382976 667227395637008531456
5155486205185134428160 120264345697836813254656 16583713586128204333056 2676196561058310651904 118477158215651103342592
1229721662674355617792 18895776100760271454208 1511474110078537695232 28773964781425822531584 4077280949661441982464
3133679751557782962176 15192216694163064750080 860334336425594307215360 565391684866412511232 5229253317236284719104
1030161746805114667008 42613259506054848512 4368225911711752257536 70969594904087892066304 10291501708279763959808
1910222114708133773312 2447855238253768081408 59855533900375475093504 1282520753729210079510528 177720282133734535200768
2188859773376491159552 21478362713249950990336 1186144112736103701676032 520256137246760828928 10867010550715683700736
192496605820259248635904 415941252894918770688 14162745852474578436096 287604123374708705984512 39950914158361288114176
11042811152169284141056 900525649923292646080512 2632266464283054309376 35133011487144768700416 5570586021023074746368
4083424411536944267264 70010983413719312105472 1461275901646127797108736 202747918041815049043968 99320168089463881203712
1190001421552621191168 15428251347811787866112 1328876556319539331072 24083475937025754923008 3466150779431985086464
3665913792114939920384 1274041443115127223091200 920725163372882034688 11150861540298814652416 206985417411932429746176
675695411217925931008 14894986930666422140928 308811672560041801547776 42851961808949837037568 5364166786809502629888
225879806460901799755776 1449470143292091138048 21867845119426842066944 3273830411708715761664 1302223382038519480320
15257789280294883295232 332868832944129514143744 46076608966601417424896 6636005969855860703232 314925305760567621844992
3154143450646760128512 50790255142573787054080 3973546554815177293824 76523321322450513297408 10750997162642848612352
102075415673268640677888 846364892252179900923904 168609930235952762827309056 19299682357582485258240 189184040979661420756992
36735031447212112478208 108355609188542939136 196032162233989103353856 2531171615578493162618880 406854478104610773925888
67034007159230433329152 334270290436524888555520 15014832974326432345882624 291464187930721522760548352 40617236537623308534808576
321159418784141140819968 5626391659853922697216 46898699899580455059456 5995493028086520217600 81372730031744372178944
13503697563756189974528 516254888430107623424 6518377338103920792174592 100315883339228495872 82221617688511275597824
1004909409738968807768064 107693142635430133760 89584349778430419533824 1585278226560940270157824 229501695979538616418304
72950694920924501639168 290121381102281009466966016 16164603280052744880128 80913834045454858321920 2806058306227280816373760
47078368374112898626093056 14387050617210836877312 59051704432608271138816 3576929473693129612722176 70422435946398790562349056
9800748674158085804130304 3471011114530673000448 77257798412041306767360 932865658200121016320 13214066541128558051328
2046765098910082138112 878506306162646450176 3978109554896601612288 102891875855856652255232 14111052875324008169472
119778063694654720704512 1643176111013448122368 18330974162897088806912 1877127372154442874880 29722958203588450451456
4593973595486060806144 578325334294773235712 90697872754303721013248 3282856414992737958363136 82909903686346145792
539427119386111508480 148129241465194840064 18754064394669629440 23757338858916033855488 349087591316251102674944
52674717059727379922944 484663332850379522048 23730068217588084637696 207666289875129422839808 4730195246796529331077120
653126187801724929966080 528794441652517666816 4572992899524843492343808 109653109133740670976 46026205854118874972160
733333290471297128595456 107601062753847541760 57223642443626072506368 1108486360756796532981760 155499414858062628913152
19018659107899617312768 75937873285138637389824 951191084229622757326848 47077953815759740047720448 3063615203241144352768
24168954361198925578240 5512766699063266508800 2271873389851687168 14252807111888718528512 138480612633705407578112
26128260077453433634816 421385107538620252160 804745483406429126656 270706189777403021099008 4283178029597928487649280
625315754117077632286720 13986354176100921245696 42798989638019936419840 170820372263695137374208 3344398489442667672371200
70126472065171669582348288 9730034966271755506679808 15487341083594762223616 49794601949567016501248 65121007847318270580359168
3403413316269194084352 12226843531099884224512 629831746346517169963008 10566380704403653474123776 3066808999023773483008
9290040942234791051264 803987686186325574156288 15805718298899257608896512 2199651186630199680696320 21428873234679278338048
446282095949545117581312 44273578407459501438402560 3845514843374388510720 34988153936433698045952 7179280659450517520384
101561687387400437760 110692710906608329162752 1538785361461883420278784 237811246422833949048832 14963772876999018676224
142428491869078350200832 3636158438759180233867264 73028862090157613169770496 10156237398976159769690112 990042186144574078976
7087301626069847638016 1050742035102098915328 12881576169332489060352 2258470159699144605696 104403177920554139648
52798100595522167373824 714591241987530808098816 109545883521131741184 59438751555590790578176 1105133867034746489405440
156904543576729925451776 3408030892869978947584 31330056750325808758784 604110122378511691808768 10584024404135150245380096
3065098597750151315456 21538450186644922302464 789424045187212664373248 15807902743368474910785536 2198055255449642911924224
4353412825395016761344 247159816022949416140800 11143208310157250295496704 699265296089570738176 5494308542735567552512
1258081987516954050560 98170329449599827968 68480277332620700811264 1056060542040163653517312 155831517978043386691584
3212989247783737229312 52338264849986120318976 786401878841460669808640 16564832816671025184899072 2297729252180455319404544
3556376455899620311040 15422169914012299838881792 780249124306692997120 152309534606715657388032 2500504503379746489368576
704799549328407920640 192667091907403543740416 3742941777000755112181760 521178756459854273970176 36202180250307238297600
8407658480399350696509440 7685536450113756463104 89192566574136875286528 15344645829864997257216 18393084316892713189376
755630391937948696182784 14687024004119747952115712 2046510550221114874789888 2778078301965534625792 29675414209179800305664
2972322533058202304512 48256043775318833496064 7277304106146998517760 4555675293462429171712 144770071829692691775488
2435154353876463981166592 3682036594187488985088 184048794009192045215744 3643369680440357539545088 506868890880055820943360
2470350141005137707008 77525942462987599085568 650594631707809808384 9514390197428509736960 1444901337857653211136
647419804539324465152 4637007847532803391488 109404656547608068620288 15076866256318509350912 1205538735440904847360
17542350566596974477312 1455438923054852866048 26957606968644079714304 3861936920575476236288 5214871306852089462784
52580405614354200788992 2631182785811851828527104 906488853815734566912 7979051547812887003136 1642193704748468928512
86259215207662600192 14905593903950449344512 236701122441234155044864 34553598151995089223680 3396551485544260960256
9464527066875662696448 185004243721894150275072 3916161369100167772372992 543059395735724614483968 889256609752843943936
34725662208478534434816 589861788366304331169792 741633900681411690496 44466836300070511443968 882210601452499747471360
122705808154300875014144 2748493339816293302272 198060359988803920723968 8629103150828765577216 1371228613407147556864
1025412945039756492800 317250175177240625545216 43966768105089088356352 288290729446202867712 3681790460456057962496
319328863670111174656 5764156630813937500160 830359812098297561088 236115761518254325760 2289091340572425715712
43980433347000416600064 171130968545468186624 3109482826730097868800 65563001325981980950528 9089008261186129494016
1200913853158591299584 49109625483006463442944 320358302108895936512 4791059097071449538560 720233506544175677440
305523088059179859968 3250937943669317566464 72028889170544464756736 9961430111259784642560 683733317078451617792
11026884500671046877184 860373085712721772544 16630190785573083414528 2335958852462881013760 4756265743385671761920
18131114605102632009728 2269190865538931975258112 9032689182298109640704 1718805012299347656704 15135357046146629632
66791731589314575859712 10146430739208948678656 2947418875572252049408 5067320724047176663040 3742923720645514885070848
520302289965788877029376 257304399660234309632 2062975660509841063936 266219870601733111808 3614404611387493449728
594105465178016186368 16715865695766478848 2312683546063464038400 32578588342819236085760 17007117652034228224
2631924638969963216896 50089447543601107042304 7065472954473302196224 700875811685045895168 1077420744169216802816
30649135864964429381632 543565142748556441944064 594216573397489680384 699687531823528148992 40202459689798846119936
811693564206096490430464 112809843637949919395840 922597987181867696128 11532205883293201072128 568975592093048455036928
157159473660116893696 1343373895019012292608 283731209344106364928 16609361705701408768 51338812412519973388288
7511420975104025165824 621234780449115209728 2157762692340611284992 39981732156006757040128 846843882371410267471872
117428759762625535934464 159536404244741193728 7535659568499849691136 127568658768516324786176 135808765895761444864
9640299957753307201536 190809226047333743984640 26542410740461205454848 13341828106054686212096 2128287339022460028715008
36707044594065833197568 6074664336232337637376 5982250520211358744576 3644009641866026383572992 507187020030508017909760
1177029405889100513280 13728067799184249454592 1276995262669740834816 21883087794983414005760 3218608330603779588096
1453979744174478458880 33650660405093748178944 580480563318321122902016 1127125742871876337664 43347160653433413828608
867795627352162125742080 120653012372364162236416 1220314972365325598720 42359812904268175769600 4670055766901132361728
707665266984691826688 324284058245425790976 60717221529922763227136 8377649781620375289856 612491136858694221824
9497996863187871334400 755795353433309315072 14430558096737974616064 2039337184375095427072 1486637371018660544512
10876028756188737830912 571517709727371140005888 2441169255461718327296 484883632280584126464 21243341163991011328
49835050901605497962496 7251874049215517687808 919703016610693120000 1856994899697204199424 851680508671773529604096
118098247792645147459584 248111808083385090048 7446342814329867337728 128107687322164029030400 200402941788310863872
9593434202057526476800 191525740579314865274880 26630641172056253661184 6018293473199783936000 553316971066963439648768
19741236804009806790656 3099626306835873005568 2130665568470453977088 907666976901640876982272 126105694121752090640384
672782616702657232896 8918686817322863165440 13855309339118129905664 1981606027500502384640 474395379180908511232
7276910593908139884544 130656872846796815073280 344758056500321583104 195057182678984194785280 27097884483691902664704
3145276853864677507072 138921128489230274658304 13142423430686069227520 1952328629213473275904 720117886967600250880
206003774833016774328320 28550578939304460943360 1906251740559861350400 31187258479948653920256 2411992585296180936704
46776656670108497739776 6531714103146616717312 95375435943168289275904 405129377414041946816512 157012386989422078714707968
185605025117004063834112 35303723419013165875200 24366291913676423168 1083977926822909534273536 180739561227013765201920
60877697184925831135232 278463817062166680842534912 38862790205754909116071936 5602878346903538368512 49219031705897735815168
84145604278531573940224 13706539311800243978240 20726360939576373248 34192846636703006326784 386031494500691627474944
22761577736118992896 619606500006545139433472 91615284760781258752000 14905224008223533563904 45987749212543579586560
2904481043970059849957376 47257465202813603726491648 13197657555568515088384 35506455705067278303232 70761645080903725332037632
9855600011137352646787072 3852069228897322401792 94243560573409979006976 14530741995279260581888 2249476476808528134144
1004534448715135844352 128069512056231826554880 17584611182391112761344 1834358901836649594880 22020471191405150076928
35158357953021116153856 5332522511954284118016 108412680574784438272 32795491085534562877440 1089841779685325816201216
94918617979882307584 27179314061046751232 3937782696176093696 126939560840983507632128 19188453395694765473792
93087244345227018240 8529881752717368492032 1550264608267216435019776 213831347426508945752064 20766920659012587520
16180982131602342543360 245135529009293520011264 20803764992839389184 373831650460303108341760 52970504484086347726848
18333907846791539195904 50086810930808602230784 1125940283699238933626880 52769432548567624416493568 23214208095348752121856
5306812869844752400384 772323243434818048 83387122543293303357440 16432654751350455795712 413681162900609564672
683611021531447033856 4969085994809441103380480 728140739531315326484480 13518047470257268850688 30513742121954669756416
214183182114529105412096 78480886598271413113585664 10889202346325688765644800 3283519966297620217856 8322000964685237583872
715890379463231744770048 11843846015289934586314752 2965421447639187062784 6644806466358682320896 17724749411472804633640960
2467546488994105118425088 2721945547801905594368 138555576866555006287872 1364532468486545080320 29579178763151313207296
293266646776033247232 3663787225786314915840 5763252590979929079808 839958586148909481984 222951108361448161280
1320229159761311432704 27708740028215100178432 160955565319594344448 41249535406954581590016 5701618540422605307904
1153713184585107767296 36072901049412063592448 4396244579092848967680 675761651197726556160 307803150209241186304
51166868220705840824320 7049280897755527512064 595995301860210507776 8257523319657929375744 12818635437517249183744
1877281777075521060864 521528134059290525696 39962009380086484041728 3083531116305033690349568 158064487985749295104
20065601616838070894592 689208588500558342520832 19107589992625049600 110601394529975549952 217147856288961527808
43039889233155670016 3621265442634008064 4223455980288616169472 54136805745182495473664 3923913038940212224
84649334376604207415296 12151761973557111816192 89140855650893283328 3381343284845763100672 36924001702577860247552
696070813940938168074240 85029455410266816512 2407736504504138858496 1037933117390357425815552 143990709489098412785664
111074518403119185920 17853458019920778362880 761155389920418256125952 116243964343236657152 29822230357676154880
3081217902640116224 72163068383185097195520 10791948305842179145728 90087123326175952896 1121766990225428749221888
155262793309320724348928 20680236372275900416 10385926532813637550080 170554307585969691295744 19844944010952298496
256224221494152448180224 35798397085946650558464 19076114506109681664000 40458007633918074814464 432963561340559127740416
47512642726366580245004288 6329754137693244096512 15276183687137113145344 237183304576622338768896 10915939553744103411810304
863138610846030495744 6076187536112996057088 11106202250311301595136 1966839631091630080000 403079261127654720
2386562366565433999360 20199721177628832432128 491823365120343040 34807430739119539486720 5556017779957087338496
95517479869021208576 110471381382126059520 53642771894278859784192 740826394183652924719104 100490605393816879104
109821480436573880320 1141726624328458419830784 161463182271868416557056 3062872051571944325120 5672413722132843855872
27483153084603365851136 652679589766982266781696 11397815065771904828702720 2774847469486538752000 4623510437945194053632
18259765559996429893632 17024631143857098533634048 2367489327439132204466176 3897243642517797208064 7615511782894002503680
257388749985238537469952 11970904492571772959326208 4825177201474468315136 1117477840298396352512 84077736986206864
12028219129745675124736 2432865878593349615616 164820571761457074536448 2908734386495918964736 17805323753491717431492608
2470075200712688600612864 701536383299101392896 1286383971035715469312 162389740840004402282496 2686454758294253278855168
638293891228058124288 1052340922247553089536 4020368226365844785987584 559693064999649432043520 19674338251966823530496
209375520975483016577024 40940879759407889212506112 6985523515506007474176 99945401779009609531392 9860722614147601540317184
1054772214103314006016 8594934478817731805184 15012064905258875224064 2519928892970652663808 20874752458150244352
20095655416945811914752 244230339649121204305920 22490700062511067136 385736088503796805664768 55941798359691402674176
3168234206030227570688 20386443647391388139520 680518533218287038234624 11427775911653254358892544 2846306902580205715456
17093908002465533361389568 2378902882940118806560768 635804453072059236352 13768263765509028184064 374311797603804512256
2503087006216522039296 302270294418804572160 3285005443039342624768 5358496285851801092096 836567177788984786944
119227463514806566912 22004446209405561602048 792777674630271550357504 30416973899169783808 12777478193291420762112
157638790715790728364032 22651505973313007616 11153809352243179159552 177164164292024425512960 22321588551024476160
267926482202241783562240 37610627375783926038528 3722789400771398467584 19401154098619924611072 230304078786842824015872
11428536246997605230313472 1068976956815685320704 6618570923022791737344 151506302779497201532928 2362125688061908169523200
669694441925848203264 3142365199284679737344 152741792624888321671168 2565019699548278621208576 608724116387178872832
2412358390391869800448 3836783633097921778417664 533941392266960039837696 4172514027508910260224 108950361539162687930368
10745850123081348307484672 1381573599384705957888 57858241137490985484288 2464954952533655309778944 187915536767836258304
1318199923557980962816 428108085211163131904 21181653829750059008 12819918677461103017984 173184948124715094900736
38060904969541670404096 670987302233493995520 7742884324715883659264 146523254218294841835520 2568922130382682660536320
533484218003220198326272 853328765885343334400 60083800379985038934016 2704439393988986630307840 244282685374333386752
37826624661996443795456 557661143926476686491648 153740617815245684736 36977716054149944049664 606873301809259077435392
140082954293787688960 908416971763526152486912 126492553881872418996224 175105850969737337503744 87271750051447760593354752
71459980250384747724800 21934105164086991745187840 12499946653688342249472 127294125982768642916352 32121510050626764013568
23642514633168332521472 1712497381313106025644032 27325034012764149563523072 5705301406358499326164992 10409564062483461701632
309192688454221722288128 6090072110548416200704 59626773401562442104832 5034441536756574584832 70383040202962632704000
15772981603597773963264 28065369046141605249024 706468550047197218996224 31975851128257993466970112 8596499282492544516096
452795538723416186028032 6592917980617095648378880 4866461255800776032256 438580485905169585799168 7178089074763077085298688
1496418996391165009330176 5209704311824309026816 155985153069612707872768 1101563712372251164672 14052095838847621922816
3172813294539498848256 880737161007233630208 7977295440485376065536 154515905380270999601152 31919169687574877831168
4506398180203788500992 176326505966923958714368 2691965044347333771264 35581130559377784176640 2517396665155103227904
39689707497762680995840 8483456263840396738560 9823317106458785480704 167404779560244925693952 7339374582704915328532480
1422668202660570595328 10922805082953560883200 3268248289144309547008 115370788949914894336 37541975929507578642432
513580674149965296041984 112290410964028357607424 4275933743128560271360 20498980675374343520256 437830363336467355271168
7651414899169260891799552 1589244026138976306855936 5554832686492294316032 8051899931257847490281472 1662985713738992058368
112055960632911751806976 1660616726299837420535808 975913413479348436992 109728587816317193551872 1806868352733629592371200
376540596934989012008960 5664404249519735177216 403927160080904818262016 1089633330672369139712 12578631095490713747456
2959064067639968530432 1370896855609444925440 25894438428244344569856 455432372840945007198208 94559568149053794418688
639889668118763536384 7399330782753955250176 547596787270602850304 8425688990019320020992 1813360676903574044672
468809373357408518144 5363259835343239643136 90475498738162742591488 235795551582912053248 5609297568648597078016
98045515376133368971264 20363406898795527536640 2554953667203889627136 99401515764928208699392 7159732285849720586240
1599763809337719652352 414036000619144478720 102348055909507570597888 21208325338082727428096 1547733168384336723968
22494724154339908124672 1506811830277566627840 24629656304350188797952 5168682183503761113088 8724389925832946089984
61779408529601591246848 6585722327043898538459136 11881740890049750237184 3317893411775064309760 19598168831911620608
155095327454757973393408 35279250641490095898624 3625219154336318750720 7639579551617645979631616 1590420291071173992644608
520663987153223876608 3771848685747122995200 4821182839029412921344 1177576718367807635456 29802233749617770496
8164513419926208249856 102299924830226724421632 21781136716611076096 114659779566842507427840 24273845532564631060480
1261971380271443607552 3786615625054905958400 101612933488228769464320 1581444514598133887401984 757422041316522852352
1749599411268981620736 1717375306078448653434880 357509880549196439748608 1667161742516793638912 37780409543172082892800
1647168768064706291171328 539331759347055460352 25126433007168391217152 356663325235233773584384 287199627372395757568
25135583362666414997504 372647411238190415085568 173130536445866541056 405458404107528376942592 84496219456028570288128
30789202624522083106816 5423194912652882872369152 14968492362855209762816 1373291790376887082024960 3042885241386572447744
32702317969086284300288 8251580394689737523200 3118266303123640287232 100969888291779415900160 1514531157494471793311744
343139005507221753692160 1837903759833191415808 21014422338605569540096 1618568594267650654208 22807039104605719887872
5298381344075869585408 1084831821932576505856 22290078197989871976448 328471763760807862599680 512669002233984188416
342656709744722435899392 77630775232350950260736 8165397131020363366400 331045326076290392915968 5356111826605934903296
74237918398223451422720 17615765297950684610560
""".split()
]

if __name__ == "__main__":
    main()
