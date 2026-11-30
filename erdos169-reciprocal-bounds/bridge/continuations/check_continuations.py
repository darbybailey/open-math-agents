"""Exact small checks of both constructions in Continuations.md. No dependencies."""
from fractions import Fraction
from functools import cache
from math import lcm
from pathlib import Path
import json


def lowbits(count):
    return (1 << count) - 1


@cache
def intervals(k, end):
    """Mask bit i represents the integer i+1; zero is an admissible subset."""
    progressions = [[] for _ in range(end)]
    for last in range(end):
        for step in range(1, last // (k - 1) + 1):
            progressions[last].append(sum(1 << (last - i * step) for i in range(k)))

    good = bytearray(1 << end)
    good[0] = 1
    best = [0] * (end + 1)
    for w in range(1, len(good)):
        j = w.bit_length()
        if good[w ^ (1 << (j - 1))] and all(w & a != a for a in progressions[j - 1]):
            good[w] = 1
            if w.bit_count() > best[j].bit_count():
                best[j] = w
    for j in range(1, end + 1):
        if best[j - 1].bit_count() > best[j].bit_count():
            best[j] = best[j - 1]
    return good, best


def harmonic(mask):
    value = Fraction()
    while mask:
        bit = mask & -mask
        value += Fraction(1, bit.bit_length())
        mask ^= bit
    return value


def mass_profile(best, start, end):
    return sum(Fraction(best[j].bit_count(), j * (j + 1)) for j in range(start + 1, end + 1))


def exact_continuations(k, start, end):
    """All choices beyond each possible prefix, including the empty continuation."""
    good, _ = intervals(k, end)
    l = lcm(*range(1, end + 1))
    weights = [0] * (1 << (end - start))
    for m in range(1, len(weights)):
        bit = m & -m
        weights[m] = weights[m ^ bit] + l // (start + bit.bit_length())
    table = {}
    for mask, valid in enumerate(good):
        if valid:
            p = mask & lowbits(start)
            val = weights[mask >> start]
            table[p] = max(table.get(p, 0), val)
    return {prefix: Fraction(value, l) for prefix, value in table.items()}


def ternary_block(k, m):
    good, best = intervals(k, 3 * m)
    witness = best[m]
    rev = sum(1 << (m - 1 - j) for j in range(m) if (witness >> j) & 1)
    choices = (witness << (2 * m - 1), rev << (2 * m - 1))
    block = max(choices, key=harmonic)
    rank = witness.bit_count()
    mass = harmonic(block)
    jmass = mass_profile(best, m, 3 * m)
    assert mass >= Fraction(2 * rank, 5 * m - 1)
    assert jmass <= Fraction(3 * rank, 2 * m)
    assert mass >= Fraction(4, 15) * jmass
    for p, optimum in exact_continuations(k, m, 3 * m).items():
        assert good[p | block] and optimum >= mass
    return block, jmass


def dyadic_block(k, m, p):
    assert k >= 6 and k < 2*p and p <= k and all(p % q for q in range(2, p))
    good, best = intervals(k, 2 * m)
    n = max(range(m, 2 * m + 1), key=lambda j: Fraction(best[j].bit_count(), j))
    d = Fraction(best[n].bit_count(), n)
    expanded = {p * a + t + 1 for a in range(n) if (best[n] >> a) & 1 for t in range(p - 1)}
    assert len(expanded) == (p - 1) * n * d
    for x in expanded:
        for diff in range(1, (p * n - x) // (k - 1) + 1):
            assert any(x + i * diff not in expanded for i in range(1, k))

    guard = (2 * m - 1) // (k - 1)
    lower, upper = m + 1 - p * n, 2 * m - 1
    shifts = range(lower, upper + 1)
    assert len(shifts) == p*n + m - 1 and lower < 0
    cover = [0] * m
    candidates = set()
    for shift in shifts:
        new = 0
        for j in range(m + 1, 2 * m + 1):
            if j - shift in expanded:
                cover[j - m - 1] += 1
                if j > m + guard:
                    new |= 1 << (j - 1)
        candidates.add(new)
    assert cover == [len(expanded)] * m
    block = max(sorted(candidates), key=harmonic)
    mass = harmonic(block)
    slot = harmonic(lowbits(2*m) ^ lowbits(m))
    kept = harmonic(lowbits(2*m) ^ lowbits(m + guard))
    beta = Fraction(p-1, p+1) * (1 - Fraction(4, k-1))
    jmass = mass_profile(best, m, 2 * m)
    assert mass >= Fraction(len(expanded), len(shifts)) * kept >= beta * d * slot >= beta * jmass
    for prefix, optimum in exact_continuations(k, m, 2 * m).items():
        assert good[prefix | block] and optimum >= mass
    return block, jmass, n, len(shifts)


def run():
    ternary = dyadic = n_ternary = n_dyadic = translations = variable_n = 0
    for k in range(3, 8):
        for m in range(1, 6):
            ternary_block(k, m)
            ternary += 1
            n_ternary += sum(intervals(k, m)[0])
    for k, p in ((6,5), (7,5), (7,7), (8,5), (8,7), (9,5), (9,7), (11,7), (11,11)):
        for m in range(1, 9):
            _, _, n, count = dyadic_block(k, m, p)
            dyadic += 1
            n_dyadic += sum(intervals(k, m)[0])
            translations += count
            variable_n += int(n != m)
    assert variable_n

    # Reuse the block embeddings at several depths of one construction.
    chained = []
    for k, start, bases, prime in ((3, 2, [2, 6], None), (7, 1, [1, 3], None),
                                   (7, 1, [1, 2, 4, 8], 7), (8, 2, [2, 4, 8], 5)):
        beyond = 0
        jmass = Fraction()
        for m in bases:
            if prime is None:
                block, part = ternary_block(k, m)
                end = 3 * m
                factor = Fraction(4, 15)
            else:
                block, part, _, _ = dyadic_block(k, m, prime)
                end = 2 * m
                factor = Fraction(prime-1, prime+1) * (1 - Fraction(4, k-1))
            assert block & beyond == 0
            beyond |= block
            jmass += part
        good, best = intervals(k, end)
        assert jmass == mass_profile(best, start, end)
        assert harmonic(beyond) >= factor * jmass
        for pref in range(1 << start):
            if good[pref]:
                assert good[pref | beyond]
        chained.append(dict(k=k, start=start, end=end, slot_bases=bases, factor=str(factor),
                            exact_profile=str(jmass), constructed_mass=str(harmonic(beyond))))
    return dict(ternary_parameter_cases=ternary, ternary_prefixes=n_ternary, dyadic_parameter_cases=dyadic,
                dyadic_prefixes=n_dyadic, dyadic_overlapping_translations=translations,
                dyadic_optimal_rank_scale_above_slot_start=variable_n, chained_controls=chained)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    receipt = run()
    path = Path(__file__).with_name('continuations_receipt.json')
    if path.exists():
        assert json.loads(path.read_text()) == receipt
    print(json.dumps(receipt, indent=2))
