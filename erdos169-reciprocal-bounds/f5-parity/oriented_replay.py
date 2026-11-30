"""Replay the two directed harmonic bounds for the fixed 156-stage f(5) witness."""
import json
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import tempfile

from check_head import prefix
from moments_audit import baseline,dec
from math import comb

def finite_prefix(h,tmax=113,scale=10**47):
    # U[t] = sum_z z^t where z is the base-5 complement of an admissible h-place suffix.
    u=[1]+[0]*tmax
    lo=hi=scale
    coeff=[[comb(t,i)*5**i*sum(a**(t-i) for a in range(1,5)) for i in range(t+1)] for t in range(tmax+1)]
    for k in range(h):
        B=5**k
        assert u[0]==4**k
        for d in (1,2,3):
            total=0
            denom=(d+1)*B
            # Sum u[t]/denom^(t+1), rounded at scale through integer Horner.
            for v in u:total=total*denom+v
            div=denom**(tmax+1)
            lo+=scale*total//div
            hi+=-(-scale*total//div) + -(-scale*u[0]//(B*d*(d+1)**(tmax+1)))
        u=[sum(k*m for k,m in zip(row,u)) for row in coeff]
    return Fraction(lo,scale),Fraction(hi,scale)

HERE=Path(__file__).resolve().parent
def result(six,two):
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    config=json.loads((HERE/'witness.json').read_text())
    h=config['h'];scale=config['scale']
    assert len(config['stages'])==six['rows']==two['stages']==156
    assert h==six['h']==two['h']==62 and scale==six['scale']==two['scale']
    a=json.loads((HERE/'result.json').read_text())
    assert a['stages']==156 and a['absolute_floor_32']=='7.87231406683641909259343697322711'
    p1=Fraction(prefix(h,128,scale),scale);p2=finite_prefix(h)[0]
    u=baseline()+sum(Fraction(5,i*(i+1)**117) for i in [1,2,3])
    lo6=Fraction(six['lower'],scale)+p1;lo2=Fraction(two['total'],scale)+p2
    bound=min(lo6,lo2)
    assert bound>Fraction(a['absolute_floor_32'])
    return {'h':h,'stages':six['rows'],'six_moment_lower_32':dec(lo6,32),'full_second_moment_lower_32':dec(lo2,32),
            'common_lower_32':dec(bound,32),'common_gain_over_full_greedy_32':dec(bound-u,32),
            'common_gain_over_previous_displayed_floor_32':dec(bound-Fraction('7.87230515201912672763396140683380'),32)}
def main():
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    with tempfile.TemporaryDirectory() as tmp:
        a=Path(tmp)/'a.json';b=Path(tmp)/'b.json'
        for script,dest,opts in [('oriented_six.py',a,['--all-reflected']),('check_second.py',b,[])]:
            subprocess.run([sys.executable,str(HERE/script),str(HERE/'witness.json'),str(HERE/'alphabets.json'),str(dest),*opts],check=True)
        r=result(json.loads(a.read_text()),json.loads(b.read_text()))
        if (HERE/'oriented_result.json').exists():
            assert r==json.loads((HERE/'oriented_result.json').read_text())
        print(json.dumps(r,indent=2))
if __name__=='__main__':main()
