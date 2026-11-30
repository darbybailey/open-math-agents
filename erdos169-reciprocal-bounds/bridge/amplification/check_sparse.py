"""Generate and exhaustively check a finite pair-linear critical model (k=3)."""
from itertools import combinations
from random import Random
import json


def build(m, seed):
    rng = Random(seed)
    triples = []
    for start in (0, m):
        other = m-start
        for i, j in combinations(range(start, start+m), 2):
            for z in range(other, other+m):
                triples.append((i,j,z) if j < z else (j,i,z))
    rng.shuffle(triples)
    reserved = {(i,i+1) for i in range(0,2*m,2)}
    taken = set(reserved)
    edges = []
    for t in triples:
        pairs = {tuple(sorted(pair)) for pair in combinations(t,2)}
        if not (pairs & taken):
            taken.update(pairs)
            edges.append(t)
    return edges, reserved


def count_colors(n, edges):
    clauses = [sum(1 << x for x in e) for e in edges]
    initial = (1, 0)
    stack = [initial]  # modulo global exchange of the two colors
    calls = witnesses = 0
    all_vertices = (1<<n)-1
    while stack:
        red, blue = stack.pop()
        calls += 1
        valid = True
        while valid:
            wanted_red = wanted_blue = 0
            unassigned = all_vertices ^ (red | blue)
            for e in clauses:
                free = e & unassigned
                if (red & e) and (blue & e):
                    continue
                if not free:
                    valid = False
                    break
                if free & (free-1) == 0:
                    if e & red:
                        wanted_blue |= free
                    else:
                        wanted_red |= free
            if not valid or wanted_blue & wanted_red:
                valid = False
                break
            if not (wanted_red | wanted_blue):
                break
            red |= wanted_red
            blue |= wanted_blue
        if not valid:
            continue
        if not unassigned:
            witnesses += 1
            continue
        var = unassigned & -unassigned
        stack.extend([(red|var,blue), (red,blue|var)])
    return witnesses, calls


def distinct_pairs(edges):
    pairs = [tuple(sorted(pair)) for edge in edges for pair in combinations(edge,2)]
    return len(pairs)==len(set(pairs))


def affine_rank(n, edges, p):
    """Rank of t0 - 2 t1 + t2 rows mod p, a lower bound on rational rank."""
    basis = {}
    for x, y, z in edges:
        row = [0] * n
        row[x], row[y], row[z] = 1, -2, 1
        while any(row):
            lead = next(i for i, val in enumerate(row) if val)
            if lead not in basis:
                inverse = pow(row[lead], -1, p)
                basis[lead] = [(val*inverse) % p for val in row]
                break
            coefficient = row[lead]
            row = [(val-coefficient*base) % p for val,base in zip(row, basis[lead])]
    return len(basis)


def main():
    m = 20
    edges, reserved = build(m, 169)
    assert all(x < y < z or x > y > z for x,y,z in edges)
    assert distinct_pairs(edges)
    assert all({int(x>=m) for x in edge}=={0,1} for edge in edges)
    before, calls = count_colors(2*m, edges)
    extended = edges + [(*pair,2*m) for pair in sorted(reserved)]
    assert distinct_pairs(extended)
    after, extended_calls = count_colors(2*m+1, extended)
    assert before==1 and after==0
    rank = affine_rank(2*m, edges, 1009)
    assert rank == 2*m-1
    print(json.dumps(dict(scalar_vertices=2*m, scalar_supports=len(edges),
                          balanced_colors_mod_swapping=before, colors_mod_swapping=before,
                          scalar_search_nodes=calls, extended_vertices=2*m+1,
                          extended_supports=len(extended), extended_2colorings=after,
                          extended_search_nodes=extended_calls,
                          all_paths_strictly_monotone=True, maximum_pair_multiplicity=1,
                          affine_rank_mod_1009=rank, rational_affine_labeling_dimension=1),indent=2))


if __name__ == '__main__':
    main()
