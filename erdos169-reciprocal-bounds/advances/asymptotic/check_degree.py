"""Finite regression checks for Power_198.md, using exact integer arithmetic."""
import json
from fractions import Fraction
from itertools import product
from math import factorial, gcd, isqrt, lcm, prod
from pathlib import Path
from random import Random


def factor(n):
    factors = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        factors[n] = 1
    return factors


def divisors(factors):
    values = [1]
    for p, e in factors.items():
        values = [v * p**j for v in values for j in range(e + 1)]
    return values


def two_groups():
    counts = {"small_prime": 0, "coprime_to_multiplier": 0}
    for h in range(1, 13):
        for qprime in range(1, 24**2 + 1):
            for q in divisors(factor(2*h*qprime)):
                if q == 1:
                    continue
                if min(factor(q)) <= 24:
                    assert q <= 24**3
                    counts["small_prime"] += 1
                else:
                    assert gcd(q, 2*h) == 1 and qprime % q == 0
                    assert q <= 24**2
                    counts["coprime_to_multiplier"] += 1
    return counts


def denominator_controls():
    """Check Q0<=R^d and p<=R^2, clearing roots by a common exponent."""
    counts = {}
    for degree in (4, 8):
        power = lcm(*range(2, degree + 1))
        total = 0
        for denominator in range(1, 4097):
            grouped = {i: 1 for i in range(2, degree + 1)}
            factors = factor(denominator)
            for p, exponent in factors.items():
                i = min(degree, max(2, exponent))
                grouped[i] *= p**exponent
            R_raised = prod(n**(power//i) for i, n in grouped.items())
            assert denominator**power <= R_raised**degree
            for p in factors:
                assert p**power <= R_raised**2
            total += 1
        counts[str(degree)] = total
    return counts


def valuation(x, p):
    if x == 0:
        return 10**6
    n = 0
    while x % p == 0:
        x //= p
        n += 1
    return n


def poly(coeffs, n):
    value = 0
    for c in reversed(coeffs):
        value = (value + c) * n
    return value


def primitive_subsequences():
    rng = Random(169198)
    report = {}
    for d in (2, 4, 8):
        V = factorial(d)*prod(factorial(j) for j in range(1,d))
        ncases = 0
        delayed = 0
        for p in (2, 3, 5, 7, 11):
            families = list(product(range(-2,3),repeat=d)) if d <= 4 else [
                tuple(rng.randrange(-12,13) for _ in range(d)) for _ in range(140)]
            for coeffs in families:
                if all(e % p == 0 for e in coeffs):
                    continue
                derivatives = [sum(i*c*x**(i-1) for i,c in enumerate(coeffs,1)) for x in range(1,d+1)]
                r = 1+min(range(d), key=lambda i: valuation(derivatives[i],p))
                q = p * rng.randrange(1, 31)
                u = V*derivatives[r-1]
                assert valuation(u,p) <= 2*valuation(V,p)
                K = 9
                mod = p
                while mod < V*V*K:
                    mod *= p
                vals = []
                for j in range(K):
                    delta = poly(coeffs,r+q*V*j)-poly(coeffs,r)
                    assert delta % q == 0
                    vals.append(delta//q)
                assert len(set(v % mod for v in vals)) == K
                for l in range(1,K):
                    for j in range(l):
                        assert valuation(vals[l]-vals[j],p) == valuation(l-j,p)+valuation(u,p)
                delayed += int(r > 1)
                ncases += 1
        report[str(d)] = {"traces": ncases, "chose_later_derivative": delayed}
    return report


def exact_exponents():
    r = Fraction(1,5)
    precision = 10**15
    a_lo = Fraction(isqrt(89*precision**2)-3*precision, 10*precision)
    a_hi = a_lo+Fraction(1,10*precision)
    def sign(a):
        return a*a+(1-2*r)*a-(1-r)
    assert sign(a_lo) < 0 < sign(a_hi)
    assert 0 < 1-a_lo < (1-a_hi)/a_hi < (1-a_lo)/a_lo < a_lo
    degrees = (4,8,16,32,64)
    exps = []
    for d in degrees:
        inv = min(2**(d-1),2*d*(d-1))
        s = Fraction(9999,10000*inv)
        assert 0 < s < min(Fraction(1,inv),Fraction(1,d+4))
        exps.append(s)
    bound = 1+r+a_lo+sum(exps)
    assert bound > Fraction('1.98002') > Fraction(99,50)
    return {"degree_chain":[128,64,32,16,8,4,2,1],
            "rigorous_exponent_lower_rational":str(bound),
            "strict_decimal_floor":"1.98002", "claimed_rational":"99/50"}


def run():
    if not __debug__:
        raise ValueError("Run Python with assertions enabled.")
    return {"quadratic_prime_split":two_groups(), "higher_denominator_controls":denominator_controls(),
            "primitive_derivative":primitive_subsequences(), "exponents":exact_exponents()}


if __name__=="__main__":
    result=run()
    output=Path(__file__).with_name("degree_receipt.json")
    if output.exists():
        if result != json.loads(output.read_text()):
            raise ValueError("The finite audit differs from its receipt.")
    print(json.dumps(result, indent=2))
