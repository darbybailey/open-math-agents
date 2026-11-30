"""Reproduce the finite sign-word controls accompanying Uniform_avoiders.md."""
import json
from fractions import Fraction
from hashlib import shake_256
from itertools import product
from math import prod


def binary_word(k, n, attempt):
    seed = f"Erdos-169-hereditary-control:{k}:{n}:{attempt}".encode("ascii")
    return int.from_bytes(shake_256(seed).digest((n + 7) // 8), "little") & ((1 << n) - 1)


def bad_progressions(bits, k, n):
    """Count every increasing monochromatic k-AP using a mask per shift."""
    total = 0
    mask = (1 << n) - 1
    for d in range(1, (n - 1) // (k - 1) + 1):
        for color in (bits, bits ^ mask):
            starts = color
            for i in range(1, k):
                starts &= color >> (i * d)
                if not starts:
                    break
            total += starts.bit_count()
    return total


def bad_direct(signs, k):
    return sum(all(signs[a + i*d] == signs[a] for i in range(1, k))
               for d in range(1, (len(signs) - 1) // (k - 1) + 1)
               for a in range(len(signs) - (k - 1)*d))


def u2_counts(bits, n):
    """Unnormalized U2 fourth power and the cube count on the interval."""
    numerator = denominator = n*n
    for h in range(1, n):
        length = n - h
        different = ((bits ^ (bits >> h)) & ((1 << length) - 1)).bit_count()
        numerator += 2 * (length - 2*different)**2
        denominator += 2 * length**2
    return numerator, denominator


def u3_counts(bits, n):
    numerator = denominator = 0
    for h in range(n):
        # The derivative has support on n-h sites. Reversing its overall
        # sign leaves the inner U2 count unchanged.
        derivative = (bits ^ (bits >> h)) & ((1 << (n - h)) - 1)
        inner_num, inner_den = u2_counts(derivative, n - h)
        multiplicity = 1 if h == 0 else 2
        numerator += multiplicity * inner_num
        denominator += multiplicity * inner_den
    return numerator, denominator


def cube_direct(signs, order):
    n = len(signs)
    total = count = 0
    for increments in product(range(1 - n, n), repeat=order):
        offsets = [0]
        for h in increments:
            offsets += [shift + h for shift in offsets]
        first, stop = -min(offsets), n - max(offsets)
        for x in range(first, stop):
            total += prod(signs[x + shift] for shift in offsets)
            count += 1
    return total, count


def restricted_statistics(signs, m):
    """Exhaust all fixed-length subprogressions by residue and shift."""
    n = len(signs)
    peak = count = energy = 0
    for d in range(1, (n - 1) // (m - 1) + 1):
        for a in range(d):
            line = signs[a::d]
            if len(line) < m:
                continue
            value = sum(line[:m])
            peak = max(peak, abs(value))
            energy += value**2
            count += 1
            for j in range(m, len(line)):
                value += line[j] - line[j - m]
                peak = max(peak, abs(value))
                energy += value**2
                count += 1
    assert count == sum(n - (m - 1)*d for d in range(1, (n - 1) // (m - 1) + 1))
    return dict(length=m, progressions=count, max_abs_sum=peak,
                mean_squared_bias=str(Fraction(energy, count*m*m)))


def word_signs(bits, n):
    return [1 if (bits >> i) & 1 else -1 for i in range(n)]


def control(k, n):
    attempts = []
    for attempt in range(100):
        word = binary_word(k, n, attempt)
        violations = bad_progressions(word, k, n)
        attempts.append(violations)
        if not violations:
            break
    else:
        raise ArithmeticError("No avoiding control word was sampled")
    signs = word_signs(word, n)
    assert bad_direct(signs, k) == 0
    return dict(k=k, N=n, sampled_word_counter=attempt, mono_AP_counts_in_draws=attempts,
                U2_fourth=str(Fraction(*u2_counts(word, n))),
                U3_eighth=str(Fraction(*u3_counts(word, n))),
                restrictions=[restricted_statistics(signs, m) for m in (k, 32, 64, 128, 256, 512) if m <= n])


def main():
    if not __debug__:
        raise SystemExit("Run without optimization flags to enable cross-checks.")
    for n in (3, 5, 7):
        for word in (0, 1, binary_word(3, n, 0)):
            signs = word_signs(word, n)
            assert bad_progressions(word, 3, n) == bad_direct(signs, 3)
            assert u2_counts(word, n) == cube_direct(signs, 2)
            assert u3_counts(word, n) == cube_direct(signs, 3)
    print(json.dumps({'controls': [control(16, 512), control(19, 4096)]}, indent=2))


if __name__ == '__main__':
    main()
