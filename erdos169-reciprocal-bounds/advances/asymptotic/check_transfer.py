"""Exact slack in the degree iteration, conditional on the stated quadratic input."""
from fractions import Fraction as F
from math import isqrt
import json


def run():
    r=F(333333,1000000)
    discriminant=5-8*r+4*r*r
    scale=10**18
    lower_root=F(isqrt((discriminant*scale**2).__floor__()),scale)
    lower=(2*r-1+lower_root)/2
    upper=lower+F(1,2*scale)
    def p(x):
        return x*x+(1-2*r)*x-(1-r)
    if not (p(lower)<0<p(upper) and upper+r<1 and 1-lower<(1-upper)/upper<(1-lower)/lower<lower):
        raise ValueError("Three-band parameter check failed")
    exponents={d:F(9999,10000*min(2**(d-1),2*d*(d-1))) for d in (4,8,16,32,64)}
    short=1+lower+r+exponents[4]+exponents[8]
    long=1+lower+r+sum(exponents.values())
    if not (short>F(32,15) and long>F('2.1366')):
        raise ValueError("Fixed degree sum is insufficient")
    return {'quadratic_input':str(r),'linear_exponent_interval':[str(lower),str(upper)],
            'degree_8_lower':str(short),'degree_64_lower':str(long),
            'proved_floor_if_quadratic_input_holds':'2.1366'}


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
