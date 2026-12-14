"""Replay the exact weighted side-wedge inequalities from side.tsv.
Only the standard library is used. Run with Python 3.10 or later.
"""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from math import prod

B = 10**10
T = 8772
DEN = 10000


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def legal(p):
    x, y, z = p
    return x >= 0 and y <= z


@lru_cache(None)
def neighbors(p):
    sites = set()
    for a in range(3):
        for b in (-1, 1):
            q = list(p)
            q[a] += b
            if legal(q):
                sites.add(tuple(q))
    return frozenset(sites)


def adjacent(sites):
    return set().union(*(neighbors(p) for p in sites))


def cost(p):
    x, y, z = p
    return (6 if x == 0 else 12) * (1 if y == z else 2)


def distance(a, b):
    return abs(a[0]-b[0]) + abs(a[1]-b[1]) + abs(a[2]-b[2])


def minima(marks):
    return min(x for x,y,z in marks), min(z-y for x,y,z in marks)


def shift(sites, dx, dy, dz):
    return tuple(sorted((x+dx, y+dy, z+dz) for x,y,z in sites))


def forms(marks, wall):
    # One extra unit represents any distance strictly above the cap.
    x, g = minima(marks)
    for i, j in product(range(1 + (x == 2)), range(1 + (g == 2))):
        yield shift(marks, i, 0, j), shift(wall, i, 0, j)


@lru_cache(maxsize=65536)
def key(marks, wall):
    live = [q for q in wall if any(distance(q,p) <= 2 for p in marks)]
    x, g = minima(marks)
    y = min(p[1] for p in marks)
    def fix(sites):
        return shift(sites, min(0, 2-x), -y, min(0, 2-g)-y)
    m, f = fix(marks), fix(live)
    z0 = max(q[2] for q in m)
    def reflect(sites):
        return tuple(sorted((x,z0-z,z0-y) for x,y,z in sites))
    return min((m, f), (reflect(m), reflect(f)))


def split(sites):
    rest = set(sites)
    while rest:
        p = min(rest, key=lambda x: (cost(x), x))
        rest.remove(p)
        if rest:
            q = min(rest, key=lambda x: (distance(p,x), cost(x), x))
            if distance(p,q) <= 2:
                rest.remove(q)
                yield frozenset((p,q))
                continue
        yield frozenset((p,))


def read(path):
    def decode(s):
        return tuple(tuple(map(int, word.split(','))) for word in s.split())
    values = {}
    for line in path.read_text(encoding="ascii").splitlines():
        num, marks, wall = line.split('\t')
        m, f = decode(marks), decode(wall)
        require(1 <= len(m) <= 2 and not set(m).intersection(f), 'bad marks')
        require(len(m+f) == len(set(m+f)) and all(map(legal,m+f)), 'bad sites')
        require(key(m,f) == (m,f) and (m,f) not in values, 'state encoding')
        require(0 < int(num) <= 4*B, 'numerator outside range')
        values[m,f] = int(num)
    for i,j in product(range(3), repeat=2):
        require((((i,0,j),), ()) in values, 'missing root')
    return values


def check(values):
    variants = rows = 0
    # At most seven groups after deletion. Using B^7 as denominator
    # also handles an empty product (a fully resolved animal).
    factors = [B**i for i in range(8)]
    for state, numerator in values.items():
        for marks, wall in forms(*state):
            variants += 1
            blocked = set(marks + wall)
            def options(p):
                return neighbors(p) - blocked
            p = min(marks, key=lambda q: (len(options(q)), cost(q), q))
            possible = options(p)
            w = cost(p)
            total = 0
            for length in range(len(possible)+1):
                for chosen in combinations(possible, length):
                    rows += 1
                    roots = (set(marks) - {p}) | set(chosen)
                    excluded = (set(wall) | {p} | possible) - roots
                    earlier = set()
                    terms = []
                    for group in split(roots):
                        others = roots - group
                        # Extra sites lost to closest-mark allocation. A tie
                        # goes to the earliest group in the fixed ordering.
                        banned = (excluded | others | adjacent(earlier)
                                  | (adjacent(others) - adjacent(group))) - group
                        child = key(tuple(sorted(group)), tuple(sorted(banned)))
                        terms.append(values[child])
                        earlier.update(group)
                    total += prod(terms) * factors[7-len(terms)]
            require(numerator * DEN**w * B**6 >= total * T**w,
                    ('failed inequality', state, marks))
    print("PASS", len(values), "states,", variants, "placements,", rows, "branches")
    print("Largest scaled value", max(values.values()))
    require(14817 * T**3 > 10000 * DEN**3, 'no separation')
    print("Separation numerator", 14817 * T**3 - 10000 * DEN**3)


if __name__ == '__main__':
    check(read(Path(__file__).with_name('side.tsv')))
