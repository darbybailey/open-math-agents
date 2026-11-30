"""Six intervals and two parity classes. No external packages are used."""
from itertools import combinations

def label(x, modulus):
    return 2*(6*x//modulus) + (x % 2)

def supports(modulus):
    distinct = set()
    for a in range(1, modulus):
        for step in range(1, modulus):
            xs = [(a+i*step) % modulus for i in range(5)]
            if any((6*x) % modulus == 0 for x in xs):
                continue
            if len({v-u for u,v in zip(xs,xs[1:])}) == 1:
                continue
            distinct.add(frozenset(label(x,modulus) for x in xs))
    return distinct

def check():
    edges = supports(21)
    total = 0
    for selected in combinations(range(12),8):
        if not any(e.issubset(selected) for e in edges):
            raise ValueError(("uncertified eight-label choice",selected))
        total += 1
    if (len(edges), total) != (37,495):
        raise ValueError("The six-interval certificate differs.")
    return {"modulus_for_obstructions":21,"distinct_supports":len(edges),
            "eight_label_masks_excluded":total,"all_odd_moduli_above":630,
            "attainable_labels":7,"limiting_density":"7/12"}

if __name__ == "__main__":
    import json
    print(json.dumps(check(), indent=2))
