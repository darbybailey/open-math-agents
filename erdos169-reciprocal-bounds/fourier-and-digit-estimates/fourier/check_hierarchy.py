"""Exact rational brackets for the Fourier profile and factor-two constants."""
import json
from fractions import Fraction as Q
from math import lcm


def tangent_coefficients(order):
    # If f(x) = tan x, the relation f' = 1 + f^2 fixes every coefficient.
    coefficients = [Q(1)]
    for j in range(1, order + 1):
        coefficients.append(sum(coefficients[i] * coefficients[j - 1 - i]
                                for i in range(j)) / (2 * j + 1))
    return coefficients


def below_root(a, tangent):
    # The row reversal of the triangular Toeplitz matrix is symmetric
    # and nonnegative. Its largest eigenvalue equals its operator norm.
    terms = [c * a ** (2 * j + 1) for j, c in enumerate(tangent)]
    scale = lcm(*(term.denominator for term in terms))
    scaled = [int(term * scale) for term in terms]
    order = len(terms) - 1
    matrix = [[(scale if i == j else 0)
               - (scaled[order - i - j] if i + j <= order else 0)
               for j in range(order + 1)] for i in range(order + 1)]
    # Sylvester's criterion with fraction-free elimination.
    previous = 1
    for i in range(order + 1):
        pivot = matrix[i][i]
        if pivot <= 0:
            return False
        for j in range(i + 1, order + 1):
            for k in range(j, order + 1):
                numerator = pivot * matrix[j][k] - matrix[i][j] * matrix[i][k]
                value, remainder = divmod(numerator, previous)
                if remainder:
                    raise ArithmeticError("Nonexact Bareiss division")
                matrix[j][k] = value
        previous = pivot
    return True


def pi_bounds():
    def arctangent(inverse):
        terms = [Q((-1) ** j, (2 * j + 1) * inverse ** (2 * j + 1))
                 for j in range(25)]
        return sum(terms[:-1]), sum(terms)
    lo5, hi5 = arctangent(5)
    lo239, hi239 = arctangent(239)
    return 16 * lo5 - 4 * hi239, 16 * hi5 - 4 * lo239


def decimal_bracket(low, high, places=12):
    scale = 10 ** places
    left = low * scale
    right = high * scale
    integers = (left.numerator // left.denominator,
                -(-right.numerator // right.denominator))
    return [f"{n // scale}.{n % scale:0{places}d}" for n in integers]


def compute(order, pi_low, pi_high):
    tangent = tangent_coefficients(order)
    low, high = Q(0), Q(1)
    for _ in range(49):
        middle = (low + high) / 2
        if below_root(middle, tangent):
            low = middle
        else:
            high = middle
    return {"highest_suppressed_odd": 2 * order + 1 if order else None,
            "profile_max_first": decimal_bracket(2 * low / pi_high,
                                                 2 * high / pi_low),
            "sufficient_first_for_factor_two": decimal_bracket(
                6 * low / (5 * pi_high), 6 * high / (5 * pi_low))}


if __name__ == "__main__":
    pi_low, pi_high = pi_bounds()
    print(json.dumps([compute(m, pi_low, pi_high) for m in (0, 1, 2, 3, 4, 7, 12)],
                     indent=2))
