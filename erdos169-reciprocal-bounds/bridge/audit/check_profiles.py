"""Exact grid checks of the piecewise-linear exponents and the mixed-branch bounds."""
from fractions import Fraction
from math import factorial


def exponent(u, k):
    n = u.numerator // u.denominator
    return n + min(1, k * (u - n))


def check(k, depth):
    t = depth + 2
    m = k * 2**t
    b = max(k**k, 2**k * (t*m)**(k-1), k*k*factorial(k)*2**k)
    points = {Fraction(j, 2*k) for j in range(2*k*(2*t+2))}
    for pivot in (t*m, b, b*m):
        points.update(Fraction(pivot + j, 1) for j in range(-2, 3))
    points = sorted(points)

    def base(u):
        return exponent(u, k)

    def extended(u):
        return min(base(u), t + u/m)

    count = 0
    won_base = won_extended = 0
    for u in points:
        if u <= depth:
            assert base(u) == extended(u)
        if b*u < base(u)**k:
            # phi'(u) <= 1 iff b*u <= (k*u)^k.
            won_base += 1
            assert b*u <= (k*u)**k
        if b*u < extended(u)**k:
            # phi'(u) <= 1/m on that branch.
            won_extended += 1
            assert b*u <= (k*u/m)**k
        for v in points:
            count += 1
            assert base(u+v) <= base(u) + base(v)
            assert extended(u+v) <= extended(u) + extended(v)
    assert won_base and won_extended
    return count, won_base, won_extended


if __name__ == "__main__":
    counts = [check(k, t) for k in (3, 4, 8, 12) for t in (1, 2, 5)]
    pairs, crossovers_a, crossovers_b = map(sum, zip(*counts))
    print(f"{pairs} pairs per original profile over {len(counts)} parameter pairs")
    print(f"{crossovers_a} and {crossovers_b} lower-envelope activations checked exactly")
