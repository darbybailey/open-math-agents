"""Run with python verify_169_product_tail.py PATH/TO/f5-parity.
Assumes the input construction and its oriented lower bound have been verified.
In copy zero keep the mass-maximizing witness. In every other copy use
cardinality-maximizing shifts. All blocks share the same support hulls.
Positive copy indices have eight base-5 digits in {0,1,2,3}; zero is also
allowed. A progression of five indices is constant: units digits force
the difference to be divisible by five, and division repeats the argument.
For x = 2*N*j + a, 1 <= a <= N, each second difference of a in an AP is
divisible by 2*N and has absolute value <= 2*(N-1). Thus the a's and j's
are separately arithmetic. Constant j reduces to a single certified fiber.
"""
from pathlib import Path
import sys, json
from math import prod
from fractions import Fraction
root = Path(sys.argv[1])
def read(name):
    return json.loads((root/name).read_text())
data = read('witness.json')
alph = read('alphabets.json')
base = Fraction(read('oriented_result.json')['common_lower_32'])
capacity = 4**data['h']
end = 1+3*(5**data['h']-1)//4
for row in data['stages']:
    m, d = row['m'], row['d']
    radix = 3*m+1+m%2
    end = max(end, row['start']+2*m*(radix**d-1)//(radix-1))
    # Average number of survivors over all radius-filter shifts.
    mods = row['radices']
    mean = Fraction(row['hits']*prod(len(alph[str(r)]) for r in mods), prod(mods))
    capacity += -(-mean.numerator//mean.denominator)
indices = [0]
for _ in range(8):
    indices = [5*j+t for j in indices for t in range(4)]
scale = 10**60
gain = Fraction(sum(capacity*scale//(end*(2*j+1)) for j in indices if j), scale)
def down32(x):
    q = x.numerator*10**32//x.denominator
    return f'{q//10**32}.{q%10**32:032d}'
print('Copies added:',len(indices)-1)
print('Gain, rounded down:',down32(gain))
print('Combined lower bound, rounded down:',down32(base+gain))
