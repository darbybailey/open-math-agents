"""Independent third/fifth harmonic certificate by two switching angles.

On (0, pi/2) take the sign +,-,+ with switches alpha_1 < alpha_2.
Reflect about pi/2 and extend oddly. For odd n its sine coefficient in
the real Fourier series is 4/(pi*n) times
1 - 2*T_n(u) + 2*T_n(v), where u=cos(alpha_1), v=cos(alpha_2).
The normalized complex fundamental therefore has modulus 2*a/pi,
where a=1-2*(u-v). A quarter-turn converts this to cosine convention.

The waveform is optimal over all real functions bounded by one with
zero third and fifth coefficients. Its sign agrees with the sign of
sin(t)*(cos(t)**2-u**2)*(cos(t)**2-v**2). This polynomial uses only
sin(t), sin(3*t), sin(5*t). Its fundamental coefficient is positive:
integrating against the displayed waveform gives its positive L1 norm,
and only the positive first sine coefficient contributes. Against any
other admissible function the integral is at most that same norm. Rotate
the first coefficient into sine phase to obtain the claimed extremum.

The switching equations and angles appear in M. G. Jayne (1976), p. 56,
https://pure.southwales.ac.uk/files/3164517/M._G._Jayne_1976_2053159.pdf .
For classical bounded Fourier interpolation see A. Ghizzetti (1950),
https://www.numdam.org/item/ASNSP_1950_3_4_1-2_131_0/ , and C. Caratheodory
and L. Fejer, Rend. Circ. Mat. Palermo 32 (1911), 218-239. The Toeplitz
form is stated in Helton and Putinar, p. 14, and Courtney, section 3:
https://mathweb.ucsd.edu/~helton/BILLSPAPERSscanned/HP07.pdf
https://nyjm.albany.edu/j/2010/16-11v.pdf .
"""

from fractions import Fraction as F


def switch_polynomial(d):
    return 64*d**6 - 240*d**4 - 40*d**3 + 180*d**2 + 48*d - 5


def sum_squared(d):
    # For d=u-v, s=u+v, T3(u)-T3(v)=d*(3*s**2 + d**2 - 3).
    return (3 - d**2 + 1/(2*d))/3


def verify():
    # After clearing denominators, both identities below have degree <= 6.
    # Seven distinct rational evaluations prove them as polynomial identities.
    for i in range(1, 8):
        d = F(i, 10)
        s2 = sum_squared(d)
        fifth_difference = d*(5*s2**2 + 10*s2*d**2 + d**4 - 5*(3*s2+d**2) + 5)
        assert 36*d*(fifth_difference-F(1, 2)) == -switch_polynomial(d)
        a = 1-2*d
        perron_polynomial = a**6 - 6*a**5 + 45*a**3 - 45*a**2 - 45*a + 45
        assert perron_polynomial == switch_polynomial(d)

    lower = F("0.080506373018245026459862630145")
    upper = lower + F(1, 10**30)
    assert 0 < lower < upper < F(1, 10)
    assert switch_polynomial(lower) < 0 < switch_polynomial(upper)
    # On (0,1/10), the derivative is bounded below by dropping its positive
    # nonconstant terms and bounding the negative powers at the right endpoint.
    assert 48 - 960*F(1, 10)**3 - 120*F(1, 10)**2 > 0

    # sum_squared is decreasing for d>0. These bounds give d<s<2-d,
    # hence 0<v=(s-d)/2<u=(s+d)/2<1 for the isolated root.
    assert upper**2 < sum_squared(upper) < sum_squared(lower) < (2-upper)**2
    a_lower, a_upper = 1-2*upper, 1-2*lower
    assert F("0.83898725396350994708027473970") < a_lower < a_upper
    assert a_upper < F("0.83898725396350994708027473972")
    return a_lower, a_upper


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    low, high = verify()
    print(f"Two-switch check passed: {low} < pi*|h_hat(1)|/2 < {high}")
