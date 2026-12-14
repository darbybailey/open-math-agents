"""Check half.tsv directly from sorted positive odd triples and exact fractions.

Invoke python3 check_half.py [path/to/half.tsv]. No generator is imported.
"""
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
import sys

# Doubled physical coordinates. A unit step in the original chamber is two here.
DIR = ((-2, 0, 0), (2, 0, 0), (0, 0, 2), (0, 0, -2), (0, -2, 0), (0, 2, 0))
SCALE = 100_000_000
T = Fraction(879, 1000)


def reverse(e):
    return DIR.index(tuple(-x for x in DIR[e]))


def state(p):
    x, y, z = p
    return min(3, (y - x) // 2), min(3, (z - y) // 2)


def successors(p):
    for e, v in enumerate(DIR):
        q = tuple(x + u for x, u in zip(p, v))
        if q[0] > 0 and q == tuple(sorted(q)):
            yield e, q


def half_cost(p):
    orbit = {tuple(sign * x for sign, x in zip(signs, order))
             for order in permutations(p)
             for signs in product((-1, 1), repeat=3)}
    return len(orbit) // 2


def geometry():
    # Each positive gap 3 can drop to 2. A gap >=4 stays capped after one step.
    # The location of the first coordinate only affects the negative x step.
    # The box contains every pair of gaps 0..4 with first coordinate 1 and 3.
    costs, moves = {}, {}
    examples = 0
    for p in combinations_with_replacement(range(1, 28, 2), 3):
        examples += 1
        g, cost = state(p), half_cost(p)
        if costs.setdefault(g, cost) != cost:
            raise ValueError("Inconsistent half-orbit sizes")
        for e, q in successors(p):
            moves.setdefault(g, {}).setdefault(e, set()).add(state(q))
    if len(moves) != 16:
        raise ValueError("Incomplete gap coverage")
    return costs, moves, examples


def read_table(path):
    rows = {}
    for line in path.read_text(encoding="ascii").splitlines():
        i, j, d, p, num = map(int, line.split("\t"))
        k = (i, j, d, p)
        if k in rows:
            raise ValueError("Duplicate key")
        rows[k] = num
    return rows


def verify(rows, costs, moves, t=T, omit_shortcut=False):
    expected = {(*g, d, p) for g in costs for d in range(6)
                for p in range(6) if d != reverse(p)}
    if set(rows) != expected:
        raise ValueError("Wrong state support")
    if any(not 0 <= num <= 2 * SCALE for num in rows.values()):
        raise ValueError("State bound outside [0,2]")
    h = {k: Fraction(a, SCALE) for k, a in rows.items()}
    gaps = []
    for (i, j, d, p), val in h.items():
        rhs = t ** costs[i, j]
        for e, locations in moves[i, j].items():
            if e == d or (not omit_shortcut and e == p):
                continue
            rhs *= 1 + max(h[(*xy, reverse(e), d)] for xy in locations)
        if val < rhs:
            raise ValueError("Insufficient state bound at " + str((i, j, d, p)))
        gaps.append(val - rhs)
    if t**3 * 37 <= 25:
        raise ValueError("No exponential separation")
    return min(gaps)


def main(path):
    costs, moves, examples = geometry()
    rows = read_table(path)
    margin = verify(rows, costs, moves)
    print("PASS", len(rows), "states from", examples, "doubled triples.")
    print("Largest scaled numerator", max(rows.values()))
    print("Minimum exact slack", margin)
    print("Upper bound per root", (1 + 2)**6)
    print("Separation numerator", 37 * 879**3 - 25 * 1000**3)
    # Inputs below are copies in memory. The submitted file is never modified.
    k = max(rows, key=rows.get)
    missing, smaller, oversized = rows.copy(), rows.copy(), rows.copy()
    del missing[k]
    smaller[k] -= 1
    oversized[k] = 2 * SCALE + 1
    tests = [("removed state", missing, {}),
             ("decreased numerator by one", smaller, {}),
             ("oversized numerator", oversized, {}),
             ("raised weight", rows, {"t": Fraction(880, 1000)}),
             ("allowed grandparent shortcut", rows, {"omit_shortcut": True})]
    for label, data, options in tests:
        try:
            verify(data, costs, moves, **options)
        except ValueError:
            print("Rejected", label)
        else:
            raise RuntimeError("Negative control unexpectedly passed: " + label)


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("half.tsv"))
