"""Directly test the deletion identity in GROWTH.md by subset enumeration."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys

from check_growth import neighbors, chamber, orbit

LIMIT = 174
ORIGIN = (0, 0, 0)
FIRST = (0, 0, 1)


@lru_cache(None)
def near(p):
    return frozenset(q for q in neighbors(p) if chamber(q))


@lru_cache(None)
def cost(p, half):
    return len(orbit(tuple(2 * t + half for t in p)))


def scan(half, strict=False):
    total = Counter()
    missing = Counter()

    def visit(occupied, frontier, blocked, weight, left, right):
        if strict or not (left or right):
            total[weight] += 1
            if FIRST not in occupied and ORIGIN not in occupied:
                missing[weight] += 1
        # Outside the root, every possible new site weighs at least six.
        # The two gaps can decrease by at most one per additional unit step.
        if not strict and weight + 6 * max(1, left, right) > LIMIT:
            return
        blocked = blocked.copy()
        frontier = set(frontier)
        while frontier:
            p = frontier.pop()
            blocked.add(p)
            if p < root or (strict and p[1] == p[2]):
                continue
            w = weight + cost(p, half)
            if w > LIMIT:
                continue
            x, y, z = p
            visit(occupied | {p}, frontier | (near(p) - blocked), blocked,
                  w, min(left, y - x), min(right, z - y))

    # The lexicographic minimum of a full shape has x = 0. Both gaps at
    # this site are at most the number of other occupied chamber sites.
    side = range(LIMIT // 6 + 2)
    roots = [FIRST] if strict else [(0, i, i + j) for i in side for j in side]
    for root in roots:
        visit({root}, near(root), {root}, cost(root, half), root[1], root[2] - root[1])
    return total, missing


def main(table):
    integer, missing = scan(0)
    half, _ = scan(1)
    strict, _ = scan(0, True)
    a = integer + half
    if table:
        ref = {int(n): int(v) for n, v in map(str.split, table.read_text().splitlines())}
        assert all(a[n] == ref[n] for n in range(1, LIMIT + 1))
        print("Matched all published test-table entries up to", LIMIT)
    for n in range(2, LIMIT, 2):
        assert a[n] - a[n + 1] == missing[n] + half[n] - strict[n]
        assert n % 6 == 0 or not strict[n]
    print("PASS", LIMIT // 2 - 1, "even-to-odd comparisons.")
    print("n  missing  half  strict  difference")
    for n in (60, 66, 72, 78, 168):
        print(n, missing[n], half[n], strict[n], a[n] - a[n + 1])


if __name__ == "__main__":
    assert __debug__
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
