"""Finite checks for the quadratic unwrapping and the three-band exponent; stdlib only."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
import json


def wrapped(values):
    return any(s - 3*r + 3*q - p for p, q, r, s in zip(values, values[1:], values[2:], values[3:]))


# Literal trial sets, to keep candidate selection separate from verification.
TRIAL_SETS = {
    (17, 9): [9, 10, 11, 12, 13, 14, 15, 16],
    (23, 13): [7, 8, 10, 12, 13, 14, 15, 17, 18, 20, 21, 22],
    (31, 17): [6, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 29, 30],
    (43, 23): [2, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 35, 36, 39],
    (61, 11): [7, 12, 18, 21, 23, 24, 26, 27, 29, 30, 32, 33, 34, 36, 39, 41, 42, 44, 45, 46, 51, 56, 57],
}


def circle_census(b, k):
    supports = set()
    total_bad = 0
    for slope in range(b):
        for curve in range(b):
            diffs = [(slope*i + curve*i*i) % b for i in range(k)]
            for x in range(b):
                values = [(x+y) % b for y in diffs]
                if wrapped(values):
                    mask = 0
                    for y in values:
                        mask |= 1 << y
                    supports.add(mask)
                    total_bad += 1
    T = set(TRIAL_SETS[b, k])
    site_mask = sum(1 << j for j in T)
    assert all(mask & site_mask != mask for mask in supports)
    accepted = Counter()
    # Independent order convention: enumerate first point, first finite
    # difference and second finite difference, using only modular addition.
    for x in T:
        for first in range(b):
            for second in range(b):
                term, step = x, first
                values = []
                for _ in range(k):
                    if term not in T:
                        break
                    values.append(term)
                    term = (term + step) % b
                    step = (step + second) % b
                if len(values) == k:
                    assert not any(values[j+3] - 3*values[j+2] + 3*values[j+1] - values[j] for j in range(k-3))
                    accepted['quadratic' if second else 'linear' if first else 'constant'] += 1
    return dict(radix=b, length=k, total_traces=b**3, wrapped=total_bad,
                distinct_wrapped_supports=len(supports), kept=sorted(T), unwrapped_in_kept=dict(accepted))


def primes(n):
    return [j for j in range(2,n+1) if all(j%u for u in range(2,isqrt(j)+1))]


def localized_controls():
    b = 10007
    counts=Counter()
    for q in range(2,19):
        inv = pow(q,-1,b)
        for e1 in range(-3,4):
            for e2 in range(-2,3):
                if gcd(q,gcd(e1,e2)) != 1:
                    continue
                for p in primes(q):
                    if q%p:
                        continue
                    if p == 2:
                        r = next(j for j in (0,1) if (e1+2*j*e2)%4)
                    else:
                        r = next(j for j in (0,1) if (e1+2*j*e2)%p)
                    U,V=2*(e1+2*r*e2),4*q*e2
                    K=7
                    mp=p
                    while mp<4*K:
                        mp*=p
                    assert len({(U*j+V*j*j)%mp for j in range(K)})==K
                    counts['local_polynomials']+=1
                    if p==2 and not U%4:
                        counts['binary_linear_valuation_two']+=1
                    B,C=e1*inv%b,e2*inv%b
                    k=r+2*q*(K-1)+1
                    small=max(abs(2*e1+4*(n+q)*e2) for n in range(k))
                    seam=small+1
                    for A in (0,13,b//3,b//2,2*b//3,b-1):
                        values=[(A+B*n+C*n*n)%b for n in range(k)]
                        if max(values)>=b-seam:
                            continue
                        subseq=values[r::2*q]
                        assert subseq == [subseq[0]+U*j+V*j*j for j in range(K)]
                        assert len({y%mp for y in subseq})==K
                        counts['surviving_subsequence_checks']+=1
                        if wrapped(values):
                            counts['genuinely_wrapped']+=1
    return dict(counts)


def exponent_test():
    # For a candidate a, the middle-band cost is small only below s_hi;
    # the other two costs are small only above the two limits below.
    r=Fraction(1,7)
    def limits(a):
        hi=(1-a)/a
        lo=max((a-r)/(1-r),(2*a-1-r)/(1-a-r))
        return lo,hi
    grid=[Fraction(n,100000) for n in range(60000,67001)]
    feasible=[a for a in grid if limits(a)[0]<=limits(a)[1]]
    a=max(feasible)
    def sign(z):
        return 7*z*z+5*z-6
    assert sign(a)<0<sign(a+Fraction(1,100000))
    return dict(grid_spacing='1/100000',checked=len(grid),up_to_inclusive=str(a),
                next_infeasible=str(a+Fraction(1,100000)),root_polynomial='7*a^2+5*a-6')


def main():
    if not __debug__:
        raise SystemExit('Enable ordinary Python assertions for the audit.')
    data={'circle_censuses':[circle_census(b,k) for b,k in [(17,9),(23,13),(31,17),(43,23),(61,11)]],
          'localization':localized_controls(), 'three_band_grid':exponent_test()}
    path=Path(__file__).with_name('quadratic_controls.json')
    path.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(dict(circles=[(t['radix'],t['length'],len(t['kept'])) for t in data['circle_censuses']],
                          localization=data['localization'],three_band_grid=data['three_band_grid'])))


if __name__=='__main__':
    main()
