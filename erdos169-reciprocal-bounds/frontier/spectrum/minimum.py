"""Certify the smallest continuous Fourier peak among all critical six-term colorings."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import importlib.util
import json

HERE=Path(__file__).resolve().parent
# The companion checkpoint code implements directed complex rotations and local grid refinement.
SOURCE=HERE.parent/'checkpoint'/'fourier'/'check_six.py'
module=importlib.util.spec_from_file_location('critical_six',SOURCE)
six=importlib.util.module_from_spec(module)
module.loader.exec_module(six)
D,P,N,Q=six.D,six.P,six.N,six.SCALE
WINNER=1453
PROBES=(222756,227292)

def legal(g):
    return all(any((g>>(a+t*d)&1)!=(g>>a&1) for t in range(1,6))
               for d in (1,2) for a in range(11-5*d))

def bulk(j,tab,character):
    p=2*D
    a=2*sum(s*tab[(z*j)%p] for z,s in character)
    b=2*sum(tab[(P*(2*r-9)*j)%p] for r in range(5))
    return a*b

def glue(j,tab):
    return [(Q*(-1)**k*tab[(2*j*P*(k-5))%(2*D)],
             Q*(-1)**k*tab[(2*j*P*(k-5)-D//2)%(2*D)]) for k in range(11)]

def point_norm2(b,pairs,g):
    real=b;imag=0
    for k,(u,v) in enumerate(pairs):
        s=2*((g>>k)&1)-1
        real+=s*u;imag+=s*v
    return real*real+imag*imag

def decimal(x,up=False):
    scale=10**12
    n=-(-(x*scale).numerator//(x*scale).denominator) if up else (x*scale).numerator//(x*scale).denominator
    return f'{n//scale}.{n%scale:012d}'

def run():
    tab,plo,phi=six.cosines(); squares={a*a%P for a in range(1,P)}
    chars=[(2*a-P,1 if a in squares else -1) for a in range(1,57)]
    masks=[g for g in range(2048) if legal(g)]
    assert len(masks)==1776 and WINNER in masks
    assert int(f'{WINNER:011b}'[::-1],2)==WINNER
    probes=[(bulk(j,tab,chars),glue(j,tab)) for j in PROBES]
    eps=F(5*(2*D),Q)
    err=1120*(2*eps+eps**2)+22*eps
    # A separate lower bound for each competing word; no off-grid assumption.
    rival=min(max(point_norm2(b,p,g) for b,p in probes) for g in masks if g!=WINNER)
    rival_lower=(F(isqrt(rival),Q**2)-err)/N
    samples={};gate=109
    for j in range(D//2+1):
        b=bulk(j,tab,chars)
        if abs(b)+11*Q**2<gate*Q**2:continue
        samples[j]=point_norm2(b,glue(j,tab),WINNER)
    largest=isqrt(max(samples.values()))
    loss=phi**2*sum((n-565)**2 for n in range(N))/(2*D**2)
    margin=F(23,10000)
    assert margin>loss+2*err+F(1,Q**2) and F(largest,Q**2)-margin>gate+2*err
    cut=(largest-23*Q**2//10000)**2
    cells=sorted(j for j,v in samples.items() if v>=cut)
    factor,arg,lo,hi=six.fine_grid(cells,[WINNER],tab,squares,plo,phi)
    lower=lo/N;upper=(hi+loss/factor**2)/N
    assert upper<rival_lower
    return dict(classified_words=3552,glue_masks_in_one_color_orientation=len(masks),
                unique_glue_mask=WINNER,minimizing_colorings=2,probe_grid_denominator=D,
                probe_numerators=list(PROBES),lower_bound_for_every_other_mask=decimal(rival_lower),
                coarse_candidate_cells=cells,fine_candidate_index=arg,fine_grid=factor*D,
                minimum_peak_lower=decimal(lower),minimum_peak_upper=decimal(upper,True))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run Python with assertions enabled.')
    answer=run();saved=HERE/'minimum.json'
    if saved.exists():assert json.loads(saved.read_text())==answer
    print(json.dumps(answer,indent=2))
