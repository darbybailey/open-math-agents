"""Check the local residue conditions against direct enumeration of a full period."""
import json
from math import gcd, prod
from fractions import Fraction


def prime_factors(n):
    ans = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            ans.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        ans.append(n)
    return ans


def check_images(limit=64):
    primitive = controls = output_checks = 0
    worst = (0, 0, 0, 0)
    for q in range(2, limit + 1):
        odd = [p for p in prime_factors(q) if p != 2]
        dyadic = gcd(8, q)
        squares = {p: {x*x % p for x in range(1, p)} for p in odd}
        for u in range(q):
            for v in range(q):
                if gcd(gcd(u,v),q) != 1:
                    continue
                primitive += 1
                for parity in (range(2) if q % 2 == 0 else [0]):
                    if q % 4 == 0 and (u + 2*v*parity) % 4 == 0:
                        continue
                    admissible = { (u*n + v*n*n) % q for n in range(q)
                        if (q % 2 or n % 2 == parity) and gcd(u+2*v*n, prod(odd)) == 1 }
                    predicted = {y for y in range(q) if
                        (y-u*parity-v*parity**2) % dyadic == 0 and
                        all(v % p == 0 or (u*u+4*v*y) % p in squares[p] for p in odd)}
                    if not predicted or not predicted <= admissible:
                        raise ValueError((q,u,v,parity,predicted-admissible))
                    controls += 1
                    output_checks += len(predicted)
                    pts = sorted(admissible)
                    max_gap = max(b-a for a,b in zip(pts,pts[1:]+[q+pts[0]]))
                    worst = max(worst,(max_gap,q,u,v))
    return dict(maximum_test_modulus=limit,primitive_quadratics=primitive,
                parity_controls=controls,regular_outputs_confirmed=output_checks,
                largest_observed_circular_spacing=worst[0],
                example_modulus_and_coefficients=list(worst[1:]))


def check_powers():
    r=Fraction(333333,10**6)
    eps=Fraction(1,100)
    q_power=1/(Fraction(3,4)-eps)
    sieve_power=max(2*q_power-1,(Fraction(5,4)+eps)*q_power)
    if not (3*r<1 and r*(1+sieve_power)<1):
        raise ValueError("Period, drift or deletion exponents do not close.")
    return dict(quadratic_deficit_exponent=str(r),gap_epsilon=str(eps),
                deletion_slack=str(1-r*(1+sieve_power)),
                period_and_seam_slack=str(1-3*r))


if __name__=="__main__":
    print(json.dumps({"local_images":check_images(),"scale_check":check_powers()},indent=2))
