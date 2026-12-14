"""Exact lower bound conditional on rho >= 657/1000."""
from pathlib import Path
from fractions import Fraction

assert __debug__
base = Path(__file__).parent
ax = {int(k):int(v) for k,v in (s.split() for s in (base/'axial.txt').read_text().splitlines())}
assert set(ax) == set(range(1,278))
table = [tuple(map(int,s.split())) for s in (base/'wide.txt').read_text().splitlines()[1:]]
assert len(table)==177 and all(t[0]==k for k,t in enumerate(table))
u = [r[2] for r in table]
data = [tuple(map(int,s.split())) for s in (base/'restricted.txt').read_text().splitlines()]
assert len(data)==176 and all(t[0]==k for k,t in enumerate(data,1))
full, narrow = [0], [0]
for k in range(1,47):
    full.append(ax[6*k]-sum(full[j]*ax[6*(k-j)+1] for j in range(k)))
for k,r,e in data:
    v = e-sum(narrow[j]*u[k-j] for j in range(k))
    assert r == v >= 0
    narrow.append(r)
    if k<=46:
        assert r <= full[k]
q = full + narrow[47:]
def lower(t):
    return sum(v*t**i for i,v in enumerate(q))
assert lower(Fraction(656998,10**6)) < 1
assert lower(Fraction(656999,10**6)) > 1
ans = lower(Fraction(657,1000))
assert ans > Fraction(10000425,10000000)
print('PASS. Q0(657/1000) > 1.0000425, interpreted as a nonnegative series.')
print('The truncated lower polynomial equals one strictly between 0.656998 and 0.656999.')
print('The hypothesis rho >= 657/1000 has not been established.')
