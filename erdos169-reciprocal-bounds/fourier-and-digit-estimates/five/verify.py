"""Check five-term reciprocal gains from quotient masks indexed by the frozen radius residue."""
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
UNIT = 10**60
PRIOR = "7.87231683104090173085835014590539"

def data(frontier):
    five = frontier / "five"
    checkpoint = frontier / "checkpoint" / "f5"
    paths = {
        five / "centered.py": "0e0a872b65419b4d6586834217cef672c49aa6bdac166175cc94fb6c56799f5e",
        five / "parameters.json": "298ae4bc9d2025d210de03d13ac9a6018b8b2948a6e9e1b3728ce282a8ceaf9e",
        five / "result.json": "146b5033fe5c335ce4d56462d71bbf55bbd8fec7660cab4d7d6317d3d38df5e4",
        checkpoint / "refined_radius.py": "f507ddfe97b3a4db970750b40fd91556e93850f4a635d7aef240e222216c8b2d",
        checkpoint / "baseline.zip": "de59ce13f741b0b7110ebc4eb6361c77286dd99f7a802daf4c9fa50f1d8e774d",
    }
    for path, digest in paths.items():
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Wrong predecessor file: {path}")
    sys.path[:0] = [str(five), str(checkpoint)]
    import centered
    import refined_radius
    with ZipFile(checkpoint / "baseline.zip") as archive:
        rows = json.loads(archive.read("f5-parity/witness.json"))["stages"]
        alphabets = json.loads(archive.read("f5-parity/alphabets.json"))
    prior = json.loads((five / "result.json").read_text())
    assert prior["strict_five_term_floor"] == PRIOR and prior["scale"] == UNIT
    return rows, alphabets, json.loads((five / "parameters.json").read_text()), prior, centered, refined_radius

def intervals(rule, modulus, maximum, check):
    cuts = rule["cuts"]
    masks = rule["masks"]
    assert all(type(t) is int for t in cuts)
    assert cuts == sorted(set(cuts)) and (cuts[0], cuts[-1]) == (0, modulus)
    assert len(cuts) == len(masks) + 1
    spans = []
    for left, right, mask in zip(cuts, cuts[1:], masks):
        assert all(type(q) is int and q >= 0 for q in mask)
        check(mask)
        for q in mask:
            lo, hi = modulus*q + left, modulus*q + right
            if lo <= maximum:
                spans.append((lo, hi))
    joined = []
    for lo, hi in sorted(spans):
        if joined and joined[-1][1] == lo:
            joined[-1] = (joined[-1][0], hi)
        else:
            assert not joined or joined[-1][1] < lo
            joined.append((lo, hi))
    return joined

def counts(prefix, step, allowance, top_square, spans):
    length = len(prefix) - 1
    def cut(x):
        return min(length, max(0, (x+step-1)//step))
    total = 0
    for lo, hi in spans:
        first = cut(lo-top_square)
        last = cut(hi-top_square-allowance)
        if first < last:
            total += prefix[last]-prefix[first]
    return total

def small_checks():
    from centered import verify_high
    from itertools import accumulate
    axis = (-2, -1, 1, 3)
    cells = {"cuts":[0, 2, 5], "masks":[[0,1,2,3], [1,2,3,4]]}
    spans = intervals(cells, 5, 100, verify_high)
    checked = 0
    for step in (1, 2, 4):
        values = [sum(x*x//step for x in pair) for pair in product(axis, repeat=2)]
        h = [values.count(i) for i in range(max(values)+1)]
        prefix = [0, *accumulate(h)]
        for z in axis:
            direct = 0
            for x, y in product(axis, repeat=2):
                low = z*z + step*(x*x//step + y*y//step)
                high = low + 2*(step-1)
                def accepts(r):
                    q, phase = divmod(r,5)
                    return q in cells["masks"][0 if phase<2 else 1]
                if all(accepts(r) for r in range(low,high+1)):
                    assert accepts(x*x+y*y+z*z)
                    direct += 1
            assert direct == counts(prefix, step, 2*(step-1), z*z, spans)
            checked += 1
    return checked

def verify(frontier, rules):
    rows, alph, settings, prior, centered, radius = data(frontier)
    numbers = [rule["row"] for rule in rules]
    assert numbers == sorted(set(numbers)) and all(1 <= j <= 64 for j in numbers)
    gains = []
    for rule in rules:
        i = rule["row"]-1
        assert prior["increments_scaled"][i] > 0
        row, param = rows[i], settings[i]
        assert param["row"] == i+1
        m, n = row["m"], row["d"]-1
        step, mod = max(1, row["step"]//16), prod(row["radices"])
        size = prod(len(alph[str(b)]) for b in row["radices"])
        c, h = param["lower_center"], param["top_center"]
        new_c, new_h = rule.get("lower_center", c), rule.get("top_center", h)
        assert type(new_c) is int and type(new_h) is int
        prefix = centered.lower_prefix(row, step, c, radius.power_bytes)
        new_prefix = prefix if new_c == c else centered.lower_prefix(row, step, new_c, radius.power_bytes)
        limit = n*(m+abs(new_c))**2 + (m+abs(new_h))**2
        new_spans = intervals(rule, mod, limit, centered.verify_high)
        old_spans = [(q*mod-param["offset"], e*mod-param["offset"])
                     for q,e in centered.runs(param["quotients"])]
        top = (3*m+1+m%2)**n
        width = 2*m*(top-1)//(3*m+m%2)
        new = old = 0
        for z in range(-m, m+1):
            square = (z-h)**2
            den = mod*(row["start"]+(m-z)*top+width)
            old += UNIT*size*counts(prefix, step, n*(step-1), square, old_spans)//den
            new += UNIT*size*counts(new_prefix, step, n*(step-1), (z-new_h)**2, new_spans)//den
        assert new > old
        gains.append(new-old)
    exact = Fraction(PRIOR) + Fraction(sum(gains), UNIT)
    t = exact.numerator*10**32//exact.denominator
    return {"strict_five_term_floor":f"{t//10**32}.{t%10**32:032d}",
            "previous_floor":PRIOR,"scale":UNIT,"rows":numbers,
            "increments_scaled":gains, "total_gain_scaled":sum(gains),
            "small_direct_checks":small_checks()}

if __name__ == "__main__":
    if not __debug__: raise SystemExit("Use ordinary Python with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frontier", type=Path, nargs="?", default=HERE.parent.parent / "frontier")
    args = parser.parse_args()
    answer = verify(args.frontier,json.loads((HERE/"parameters.json").read_text()))
    saved = HERE/"result.json"
    if saved.is_file():
        assert answer == json.loads(saved.read_text())
    print(json.dumps(answer,indent=2))
