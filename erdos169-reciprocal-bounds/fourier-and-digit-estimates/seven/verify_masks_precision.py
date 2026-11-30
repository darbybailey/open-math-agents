"""Refine the directed Method A lower bound in the public seven-term certificate."""
import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import sys

SCALE = 10**55
PRECISION = 3072


def pinned_modules(root):
    helper = root / 'checkpoint' / 'f5' / 'refined_radius.py'
    manifest = Path(__file__).with_name('checkpoint.sha256')
    for line in manifest.read_text().splitlines():
        digest, rel = line.split('  ', 1)
        if hashlib.sha256((root / rel).read_bytes()).hexdigest() != digest:
            raise ValueError(f'Unexpected checkpoint bytes in {rel}')
    sys.path.insert(0, str(root / 'seven'))
    sys.path.insert(1, str(helper.parent))
    import verify
    from refined_radius import power_bytes

    def histogram(poly, power, upper_size):
        total = sum(poly)**power
        width = ((total * upper_size).bit_length() + 7) // 8
        size = power * (len(poly) - 1) + 1
        packed = b''.join(x.to_bytes(width, 'little') for x in poly)
        raw = power_bytes(packed, power, size * width)
        coeffs = [int.from_bytes(raw[i:i + width], 'little') for i in range(0, len(raw), width)]
        assert sum(coeffs) == total
        return coeffs

    verify.lower_histogram = histogram
    return verify


def down(x, digits=32):
    m = 10**digits
    z = x.numerator * m // x.denominator
    return f'{z // m}.{z % m:0{digits}d}'


def run(root, trace=None):
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    verify = pinned_modules(root)
    verify.verify_masks()
    w = json.loads((root / 'seven' / 'witness.json').read_text())
    rows = verify.place(w)
    previous = json.loads((root / 'seven' / 'result.json').read_text())
    assert len(rows) == len(w['stages']) == 150
    assert previous['precision'] == 768 and verify.UNIT == SCALE
    before = Fraction(previous['method_A'])
    alternatives = json.loads(Path(__file__).with_name('alternate_masks.json').read_text())
    config = {j: (rad, offset, mask) for j, rad, offset, mask in alternatives}
    assert len(config) == len(alternatives) and all(0 <= j < len(rows) for j in config)
    shapelist = json.loads(Path(__file__).with_name('alternate_shapes.json').read_text())
    shapes = dict(shapelist)
    assert len(shapes) == len(shapelist) and all(0 <= j < len(rows) for j in shapes)
    gain = 0
    selection = []
    shape_wins = 0
    alt_wins = 0
    improved_rows = 0
    for j, (row, (lo, hi)) in enumerate(zip(w['stages'], rows)):
        old_A, _, _ = verify.stage(row, lo, hi, precision=768)
        new_A, _, _ = verify.stage(row, lo, hi, precision=PRECISION)
        best = max(old_A, new_A)
        source = 'refined' if new_A > old_A else 'original'
        if j in config:
            rad, offset, mask = config[j]
            assert rad and all(p in verify.MASKS for p in rad) and mask > 0
            candidate = dict(row, radices=rad, offset=offset, high_mask=mask)
            alt_A, _, _ = verify.stage(candidate, lo, hi, precision=PRECISION)
            if alt_A > best:
                source = 'mask'
                best = alt_A
        if j in shapes:
            candidate = shapes[j]
            m, d = candidate['m'], candidate['d']
            assert m >= 1 and d >= 2 and candidate['radices']
            b = 3 * m + 1 + m % 2
            shape_hi = lo + 2 * m * (b**d - 1) // (b - 1)
            assert lo < shape_hi <= hi
            shape_A, _, _ = verify.stage(candidate, lo, shape_hi, precision=PRECISION)
            if shape_A > best:
                source = 'shape'
                best = shape_A
        alt_wins += source == 'mask'
        shape_wins += source == 'shape'
        improved_rows += best > old_A
        gain += best - old_A
        selection.append(dict(row_index=j, source=source, old_A=old_A, selected_A=best))
    if trace is not None:
        trace.write_text(json.dumps(selection, indent=2) + '\n')
    increment = Fraction(gain, SCALE)
    floor = down(before + increment)
    assert before + increment > Fraction(floor)
    return {
        'stages': len(rows), 'alternatives_checked': len(config), 'alternate_wins': alt_wins,
        'shapes_checked': len(shapes), 'shape_wins': shape_wins, 'rows_improved': improved_rows,
        'precision': PRECISION, 'head_digits': w['h'], 'method': 'A',
        'original_method_A': previous['method_A'], 'scaled_gain': gain,
        'gain_floor': down(increment), 'strict_floor': floor,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkpoint', type=Path)
    parser.add_argument('--trace', type=Path, help='Write an optional per-row comparison.')
    args = parser.parse_args()
    answer = run(args.checkpoint.resolve(), args.trace)
    receipt = Path(__file__).with_name('masks_result.json')
    if receipt.exists():
        assert answer == json.loads(receipt.read_text())
    print(json.dumps(answer, indent=2))
