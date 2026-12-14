#!/usr/bin/env python3
"""Finite exact transfer proof for a strict-tail subfamily of A376971.
All arithmetic uses Python integers. Runs with or without -O.
"""
from collections import defaultdict
from itertools import product
from pathlib import Path
from time import monotonic

N = 176
Y = 5
CAP = 25
CONTROL = 30
CELLS = [(x, y) for y in range(Y + 1) for x in range(min(y, 1) + 1)]
AXIS = 1  # bit for (0,0)
INITIAL = (AXIS,)


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def merge(parts, bridges):
    """Glue new components using each surviving old one as a bridge."""
    parts = list(parts)
    for bridge in bridges:
        touched = [p for p in parts if p & bridge]
        if not touched:
            return None
        if len(touched) > 1:
            parts = [p for p in parts if not p & bridge] + [sum(touched)]
    return tuple(sorted(parts))


def make_layers():
    choices = []
    for mask in range(1, 1 << len(CELLS)):
        selected = {p: 1 << i for i, p in enumerate(CELLS) if mask & (1 << i)}
        cost = sum(1 if y == 0 else 4 if x == 0 or x == y else 8
                   for x, y in selected)
        if cost > CAP:
            continue
        bridges = []
        for (x, y), bit in selected.items():
            for q in ((x - 1, y), (x, y - 1)):
                if q in selected:
                    bridges.append(bit | selected[q])
        parts = merge(selected.values(), bridges)
        height = 1 + max(y for x, y in selected)
        choices.append((mask, parts, cost, height))
    return choices


def make_graph():
    """A state partitions the last occupied layer by connectivity so far."""
    choices = make_layers()
    states = [INITIAL]
    ids = {INITIAL: 0}
    graph = []
    for old in states:
        steps = []
        for mask, parts, cost, height in choices:
            if not all(p & mask for p in old):
                continue
            new = merge(parts, old)
            if new not in ids:
                ids[new] = len(states)
                states.append(new)
            steps.append((ids[new], cost, height))
        graph.append(steps)
    return states, graph


def transfer():
    states, graph = make_graph()
    print(len(states), 'states and', sum(map(len, graph)), 'transitions')
    counts = [1] + [0] * N
    axial = [1] + [0] * N

    def finish(s, k, amount):
        if len(states[s]) == 1:
            counts[k] += amount
            if states[s][0] & AXIS:
                axial[k] += amount

    # Only 001 is allowed initially. Through height Y the strict inequality
    # y < z depends on z. At height Y+1 every retained layer is allowed.
    frontier = {(0, 1): 1}
    for z in range(1, Y + 1):
        next_frontier = defaultdict(int)
        for (s, k), v in frontier.items():
            finish(s, k, v)
            for t, cost, min_z in graph[s]:
                if min_z <= z + 1 and k + cost <= N:
                    next_frontier[t, k + cost] += v
        frontier = next_frontier

    # Every further transition raises total mass strictly.
    pending = [[0] * len(states) for _ in range(N + 1)]
    for (s, k), v in frontier.items():
        pending[k][s] = v
    for k in range(Y + 1, N + 1):
        for s, v in enumerate(pending[k]):
            if not v:
                continue
            finish(s, k, v)
            for t, cost, _ in graph[s]:
                if k + cost <= N:
                    pending[k + cost][t] += v
    return counts, axial


def primitive(axial):
    # Unique factorization at the first admissible cut.
    r = [0] * (N + 1)
    for k in range(1, N + 1):
        r[k] = axial[k] - sum(r[j] * axial[k - j] for j in range(1, k))
        require(r[k] >= 0, 'negative primitive count')
    return r


def independent_control():
    """Direct connected-set expansion, with explicit cuts. No transfer states."""
    from itertools import permutations
    c = [1] + [0] * CONTROL
    t = [1] + [0] * CONTROL
    r = [0] * (CONTROL + 1)
    used = set()
    layers = defaultdict(int)
    blocked = {(0, 0, 1)}

    def visit(p, k, todo):
        x, y, z = p
        w = len(set(permutations(p))) * 2 ** sum(a > 0 for a in p) // 6
        if k + w > CONTROL or layers[z] + w > CAP:
            return
        k += w
        layers[z] += w
        used.add(p)
        c[k] += 1
        top = max(b for _, _, b in used)
        if (0, 0, top) in used:
            t[k] += 1
            if all(any(b > h and a >= b - h for _, a, b in used)
                   for h in range(1, top)):
                r[k] += 1
        new = []
        for i, step in product(range(3), (-1, 1)):
            q = list(p)
            q[i] += step
            a, b, d = q
            q = tuple(q)
            if 0 <= a <= b < d and a <= 1 and b <= Y and q not in blocked:
                blocked.add(q)
                new.append(q)
        options = todo + new
        for i, q in enumerate(options):
            visit(q, k, options[i + 1:])
        blocked.difference_update(new)
        used.remove(p)
        layers[z] -= w

    visit((0, 0, 1), 0, [])
    return c, t, r


def main():
    start = monotonic()
    c, t = transfer()
    r = primitive(t)
    for a, b in zip((c, t, r), independent_control()):
        require(a[:CONTROL + 1] == b, 'independent control mismatch')
    for k in range(N + 1):
        require(8 * c[k] * 10000**k >= 14817**k, 'base case failed')
    excess = sum(r[k] * 10000**k * 14817**(N - k) for k in range(1, N + 1)) - 14817**N
    require(excess > 0, 'renewal inequality failed')
    table = 'k C T R\n' + ''.join(f'{i} {c[i]} {t[i]} {r[i]}\n' for i in range(N + 1))
    expected = Path(__file__).with_name('wide.txt')
    if expected.exists():
        require(expected.read_text() == table, 'published coefficients differ')
    else:
        print(table)
    print('Direct counts agree through', CONTROL)
    print('Positive integer excess', excess)
    print('PASS. C(k) >= (14817/10000)^k / 8 for all k >= 0.')
    print('Elapsed seconds', round(monotonic() - start, 2))


if __name__ == '__main__':
    main()
