"""Check finite critical-color spectra using integer counting. Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path
import json


def ap_free(word, length):
    """Check both color classes by shifted bitset intersection."""
    n = len(word)
    all_bits = (1 << n) - 1
    bits = sum(int(digit) << i for i, digit in enumerate(word))
    for d in range(1, (n - 1) // (length - 1) + 1):
        for color in (bits, bits ^ all_bits):
            intersect = color
            for i in range(1, length):
                intersect &= color >> (i * d)
            if intersect:
                return False
    return True


def critical_words(n, k):
    # All two-colourings, normalizing by global colour swap.
    checks = [[sum(1 << (i - d * j) for j in range(1, k))
               for d in range(1, i // (k - 1) + 1)] for i in range(n)]
    def extend(i, bits):
        if i == n:
            yield tuple((bits >> j) & 1 for j in range(n))
            return
        for b in range(2):
            sign = bits if b else ~bits
            if all(mask & sign != mask for mask in checks[i]):
                yield from extend(i + 1, bits | (b << i))
    return extend(1, 0)


def u2_fourth(word):
    n = len(word)
    bits = sum(int(b) << i for i, b in enumerate(word))
    numerator = denominator = n*n
    for h in range(1, n):
        mask = (1 << (n - h)) - 1
        differ = ((bits ^ (bits >> h)) & mask).bit_count()
        correlation = n - h - 2 * differ
        numerator += 2 * correlation**2
        denominator += 2 * (n - h)**2
    return Fraction(numerator, denominator)


def u2_direct(word):
    # Independent cube definition for the two short lengths.
    c = [2*z-1 for z in word]
    total = count = 0
    for x in range(len(c)):
        for y in range(len(c)):
            for z in range(len(c)):
                last = y + z - x
                if 0 <= last < len(c):
                    total += c[x]*c[y]*c[z]*c[last]
                    count += 1
    return Fraction(total,count)


def k6_words():
    # Kouril and Paul (2008), section 10. Independent character construction
    # of the non-glue positions, matched to the published 56-position seed.
    p = 113
    chi = [0] + [1 if pow(x, 56, p) == 1 else -1 for x in range(1, p)]
    signed = [(-1)**n * chi[n % p] for n in range(1131)]
    B = tuple(int(b) for b in '01111001000001011110111001111101101110100011101001010011')
    negative = lambda xs: tuple(1-b for b in xs)
    block = B + negative(B[::-1])
    for j in range(10):
        lo = 113*j+1
        reference = block if j % 2 == 0 else negative(block)
        assert tuple((x+1)//2 for x in signed[lo:lo+112]) == reference
    assert sum(chi)==0
    for shift in range(1, p):
        assert sum(chi[x]*chi[(x+shift)%p] for x in range(p))==-1
    for glue in product((0,1),repeat=11):
        if not ap_free(glue,6):
            continue
        word = [(x+1)//2 for x in signed]
        word[::113] = glue
        yield word,abs(sum((-1)**j*(2*b-1) for j,b in enumerate(glue)))


def finite_controls():
    out = {}
    for k,n in ((3,8),(4,34)):
        vals = []
        for w in critical_words(n,k):
            assert ap_free(w,k)
            val = u2_fourth(w)
            assert val == u2_direct(w)
            vals.append(val)
        out[str(k)] = dict(length=n,words_up_to_global_sign=len(vals),min_U2_fourth=str(min(vals)),max_U2_fourth=str(max(vals)))
    five=tuple(int(c) for c in '110001011100001000010010111010001111011110111100010111000010000100001110100011110111101101000101110000100001000011101000101101111011110001011100001000010000111010001111011110111')
    assert len(five)==177 and ap_free(five,5)
    out['5']=dict(length=177,selected_words=1,U2_fourth=str(u2_fourth(five)))
    vals=[]; hist=Counter()
    for w,g in k6_words():
        assert ap_free(w,6)
        vals.append(u2_fourth(w))
        hist[g]+=1
    assert sum(hist.values()) == 1776 and hist == {1:784,3:588,5:302,7:90,9:12}
    # Rigorous rounding of (10 sqrt(113) + g)/1131.
    floor_peak = lambda g: (isqrt(113*100*10**24)+g*10**12)//1131
    out['6'] = dict(length=1131,words_up_to_global_sign=len(vals),min_U2_fourth=str(min(vals)),max_U2_fourth=str(max(vals)),
                    bridge_abs_counts=dict(sorted(hist.items())),peak_grid_denominator=226,
                    worst_grid_peak_lower_scaled_1e12=floor_peak(min(hist)),best_grid_peak_lower_scaled_1e12=floor_peak(max(hist)))
    return out


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run with ordinary Python assertions enabled.")
    data=finite_controls()
    print(json.dumps(data,indent=2))
