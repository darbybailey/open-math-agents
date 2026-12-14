"""Integer transfer certificate for the three-track reduction of A376971.

Python 3.9+, standard library only.  Run with assertions enabled.
"""
from collections import Counter
from functools import lru_cache

assert __debug__
LIMIT = 28
STATES = ("003", "020", "022", "100", "101", "103", "110", "111")
TRACKS = ((0, 0), (0, 1), (1, 1))


def orbit_cost(p):
    x, y, z = p
    assert 0 <= x <= y <= z and x < z
    return ((1 << sum(t > 0 for t in p)) * (3 if x == y or y == z else 6)) // 6


def edges(points):
    return [(i, j) for i, p in enumerate(points)
            for j, q in enumerate(points[:i])
            if sum(abs(a - b) for a, b in zip(p, q)) == 1]


def partition(active, pairs, terminal):
    """Keep precisely the components reaching the three indicated ports."""
    comp = {i: i for i in active}
    for i, j in pairs:
        if i in comp and j in comp and comp[i] != comp[j]:
            old, new = comp[j], comp[i]
            comp = {k: new if c == old else c for k, c in comp.items()}
    labels = {}
    code = ""
    for t, i in enumerate(terminal, 1):
        if i in comp:
            code += labels.setdefault(comp[i], str(t))
        else:
            code += "0"
    if set(comp.values()) == set(labels):
        assert code in STATES
        return code
    return None


def seeds(height):
    # Height zero designates the odd prefix with its center already removed.
    if not height:
        pts = [(0, 0, 1)] + [(x, y, 2) for x, y in TRACKS]
        layer = 2
    else:
        layer = height
        pts = [(x, y, z) for z in range(1, height + 1)
               for y in range(z + 1) for x in range(y + 1)
               if x < z and (x, y, z) != (0, 0, 1)]
    port = [pts.index((x, y, layer)) for x, y in TRACKS]
    adj = edges(pts)
    for mask in range(1, 1 << len(pts)):
        if height == 0 and not mask & 1:
            continue
        active = [i for i in range(len(pts)) if mask >> i & 1]
        sites = [pts[i] for i in active]
        if height and not any(y == z and (height == 2 or z == 3)
                              for x, y, z in sites):
            continue
        w = sum(map(orbit_cost, sites))
        if w > LIMIT:
            continue
        sig = partition(active, adj, port)
        if sig:
            yield w, sig, any(x == 0 for x, y, z in sites), any(x == y for x, y, z in sites)


@lru_cache(None)
def extend(sig, mask):
    active = [i for i in range(3) if sig[i] != "0"]
    active += [3 + i for i in range(3) if mask >> i & 1]
    pairs = [(i, j) for i in range(3) for j in range(i) if sig[i] == sig[j]]
    pairs += [(i, i + 3) for i in range(3)] + [(3, 4), (4, 5)]
    return partition(active, pairs, (3, 4, 5))


def counts(heights):
    rows = [Counter() for _ in range(LIMIT + 1)]
    for h in heights:
        for w, s, first, second in seeds(h):
            rows[w][s, first, second] += 1
    for w, row in enumerate(rows):
        for (s, first, second), n in row.items():
            for mask in range(1, 8):
                target = extend(s, mask)
                j = w + (mask & 1) + 4 * ((mask >> 1) & 1) + 4 * (mask >> 2)
                if target and j <= LIMIT:
                    rows[j][target, first or bool(mask & 3), second or bool(mask & 5)] += n
    return [{s: row[s, True, True] for s in STATES} for row in rows]


def connected(s, v):
    if v == "end":
        return len(set(s) - {"0"}) == 1
    # Two partitions on opposite sides of the cut, joined at common ports.
    active = [i for i, c in enumerate(s + v) if c != "0"]
    pairs = [(i, i + 3) for i in range(3)]
    for shift, state in [(0, s), (3, v)]:
        pairs += [(i + shift, j + shift) for i in range(3)
                  for j in range(i) if state[i] == state[j]]
    seen = {active[0]}
    for _ in range(6):
        for i, j in pairs:
            if i in active and j in active and (i in seen or j in seen):
                seen.update((i, j))
    return seen == set(active)


def main():
    odd = counts([0])
    even = counts([2, 3])
    for w in range(20, 29):
        assert all(even[w][s] >= odd[w][s] for s in STATES)
    print("Statewise comparison passed at all 8 states, weights 20 to 28.")
    print("Positive deficits only. Each pair is weight:count.")
    for v in STATES + ("end",):
        defects = {}
        for w in range(1, LIMIT + 1):
            delta = sum(odd[w][s] - even[w][s] for s in STATES if connected(s, v))
            if delta > 0:
                defects[w] = delta
        assert all(w <= 14 for w in defects)
        assert max(defects.values(), default=0) <= 4
        assert sum(defects.values()) <= 24
        print(v, sum(defects.values()), " ".join(f"{k}:{x}" for k, x in defects.items()))
    print("PASS. Unmatched prefixes remain at lower weights.")


if __name__ == "__main__":
    main()
