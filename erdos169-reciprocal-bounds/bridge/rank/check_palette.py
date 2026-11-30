"""Exact integer checks of mixed-product density envelopes on finite catalogues."""
from fractions import Fraction as F
from itertools import combinations, product
import json


def brute(items, budget):
    """Maximum log-length of a word whose denominator product is at most budget."""
    if not items:
        return 0
    others, (length, den) = items[:-1], items[-1]
    best = 0
    n = 0
    while budget:
        best = max(best, n*length + brute(others, budget))
        budget //= den
        n += 1
    return best


def minimum_denominators(items, cap):
    # To reach a positive integer log-length x, put the last factor at the end.
    ans = [1]
    for x in range(1, cap+1):
        ans.append(min(den*ans[max(0,x-length)] for length,den in items))
    return ans


def check():
    catalogs = 0
    dual_checks = 0
    cells = 0
    best = F(0)
    for denom in combinations(range(2,9),3):
        for lengths in combinations(range(1,8),3):
            items = list(zip(lengths,denom))
            min_den = minimum_denominators(items, 50)
            unique = sum(max((F(1,d) for L,d in items if L>=x),default=F()) for x in range(1,max(lengths)+1))
            envelope = sum(F(1,d) for d in min_den[1:])
            upper = sum(max((F(1,d-1) for L,d in items if L>=x),default=F()) for x in range(1,max(lengths)+1))
            if not unique <= envelope <= upper <= 2*unique:
                raise ValueError((items,unique,envelope,upper))
            for budget in (2,3,6,8,12,16,24,32,64,128):
                oracle = brute(items,budget)
                alt = max(x for x,d in enumerate(min_den) if d<=budget)
                if oracle!=alt:
                    raise ValueError((items,budget,oracle,alt))
                dual_checks+=1
            best=max(best,envelope/unique)
            catalogs+=1

    for m in range(1,17):
        # Binary log-length m; ternary log-length m+h.
        for h in range(m//2+1):
            cap=13*m
            data = minimum_denominators([(m,2),(m+h,3)],cap)
            for x,d in enumerate(data[1:],1):
                block, rem = divmod(x-1,m)
                improve = block>=1 and rem<h
                expect = 3*(2**(block-1)) if improve else 2**(block+1)
                if d!=expect:
                    raise ValueError((m,h,x,d,expect))
                cells+=1
            extra = F(0)
            for x,d in enumerate(data[1:],1):
                extra += F(1,d)-F(1,2**((x+m-1)//m))
            if extra != F(h,6)*(1-F(1,2**12)):
                raise ValueError((m,h,extra))

    return dict(catalogues=catalogs,independent_budget_checks=dual_checks,
                largest_truncated_gain_ratio=str(best),
                binary_ternary_cells=cells)


if __name__=="__main__":
    print(json.dumps(check(),indent=2))
