"""Check the parameter arithmetic in Higher_degree_transfer.md, using rationals."""

from fractions import Fraction as F


def check():
    quadratic = F(333333, 10**6)
    linear_floor = F(666666, 10**6)
    # The positive root of P_r exceeds linear_floor, since the constant term
    # is negative and this test point is positive and strictly between roots.
    polynomial = linear_floor**2 + (1 - 2 * quadratic) * linear_floor - (1 - quadratic)
    if not (0 < quadratic < F(1, 3) and linear_floor > 0 and polynomial < 0):
        raise ArithmeticError("Lower-degree parameters are invalid")

    factor = 1 - F(1, 10**6)
    attained = 1 + quadratic + linear_floor + factor / 8
    upper_series_partial = F(17, 8)
    for j in range(3, 11):
        d = 2**j
        term = F(1, d * (d - 1))
        s = factor * term
        if not (0 < s < term and (2 * d + 3) * s < 1):
            raise ArithmeticError(f"Failed exponent conditions in degree {d}")
        attained += s
        upper_series_partial += term

    target = F(214836, 100000)
    if attained <= target:
        raise ArithmeticError("Fixed finite construction does not reach target")

    # For d = 2^j >= 2, 1/[d(d-1)] <= 2/d^2. To enclose the
    # limiting series to seven decimals, compute through j=16 first.
    for j in range(11, 17):
        d = 2**j
        upper_series_partial += F(1, d * (d - 1))
    remaining_upper = F(8, 3 * 4**17)
    lower = F(21483618, 10**7)
    upper = F(21483619, 10**7)
    if not lower < upper_series_partial < upper_series_partial + remaining_upper < upper:
        raise ArithmeticError("Series enclosure failed")
    print(f"PASS: certified exponent > {target}, degrees through 1024.")
    print("PASS: 2.1483618 < limiting series < 2.1483619.")


if __name__ == "__main__":
    check()
