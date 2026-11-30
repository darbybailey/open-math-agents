"""Replay the opposite-box test on the project's two-dimensional arithmetic witnesses."""
from itertools import combinations
import json
from math import factorial
from fractions import Fraction

# Rows are the original grid witnesses in imr169_now/grid/results.json.
CASES = [
    (3, "11001100", [90, 195, 180, 97, 0, 134, 45, 195]),
    (4, "1101110001011011100010010111000100", [
        15955583415, 15955583415, 15938798007, 16785408, 15955583415,
        15955583415, 0, 15940289463, 15955583415, 2534597340, 0, 0, 0,
        13422034945, 13422034945, 15955583415, 2533601646, 13422034945,
        15955583415, 2534068698, 2533597622, 16384, 0, 16785408,
        13422034945, 15955583415, 15955583415, 0, 15955583415,
        15940289463, 0, 15955583415, 15955583415, 15940289463,
    ]),
]


def check_case(k, color, rows):
    n = len(rows)
    assert len(color) == n and color.count('1') == n // 2
    for step in range(1, (n-1)//(k-1) + 1):
        for start in range(n-(k-1)*step):
            assert len({color[start+i*step] for i in range(k)}) == 2
    points = {(i, j) for i, row in enumerate(rows) for j in range(n) if row >> j & 1}
    boxes = {str(i)+str(j): [] for i in range(2) for j in range(2)}
    for x, y in sorted(points):
        boxes[color[x]+color[y]].append((x,y))

    # Test all arithmetic paths, including stationary coordinate axes.
    total_ap = 0
    for a, b in points:
        for c, d in points:
            if (a, b) == (c, d):
                continue
            if all((a+i*(c-a), b+i*(d-b)) in points for i in range(2,k)):
                total_ap += 1
    assert total_ap == 0

    first, second = max([("00", "11"), ("01", "10")],
                        key=lambda pair: len(boxes[pair[0]])*len(boxes[pair[1]]))
    a, b = boxes[first], boxes[second]
    raw_paths = 0
    for group in combinations(a, k-1):
        if len({x for x,_ in group}) == k-1 and len({y for _,y in group}) == k-1:
            raw_paths += factorial(k-1)*len(b)
    eta = (4*Fraction(len(points), n*n)-1)/6
    density_product = Fraction(len(a)*len(b), (n//2)**4)
    assert density_product >= eta and raw_paths > 0
    return dict(k=k, n=n, witness_size=len(points), color=color,
                all_box_sizes={c:len(pts) for c,pts in boxes.items()},
                oriented_box_pair=[first,second], cube_eta=str(eta),
                box_density_product=str(density_product),
                ordered_surrogate_paths_first_k_minus_one_then_opposite=raw_paths,
                ordered_arithmetic_paths_in_whole_witness=total_ap)


if __name__ == "__main__":
    print(json.dumps([check_case(*case) for case in CASES], indent=2))
