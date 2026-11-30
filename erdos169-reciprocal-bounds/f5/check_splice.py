"""Standard-library checker for the reported improvement over the entire base-five greedy sum."""
from itertools import product
from math import isqrt,prod,comb
from pathlib import Path
import json, hashlib
ROOT=Path(__file__).resolve().parent


def allowed(digits,m):
    A=set(digits)
    if m<3 or m%2==0 or min(A)<0 or max(A)>=m or len(A)!=len(digits):
        raise ValueError('invalid radius alphabet')
    for a,b,c in product(digits,repeat=3):
        if a==b==c:continue
        # Continue the unique degree <=2 polynomial modulo odd m, from three evaluations.
        f=(3*c-3*b+a)%m
        g=(3*f-3*c+b)%m
        if f in A and g in A:raise ValueError(('quadratic pattern',m,[a,b,c,f,g]))


def bucket_count(m,d,width,left,length):
    bound=2*m+1;digits=[]
    if not width:raise ValueError('empty width')
    for j in range(m*m//width+1):
        high=min(m,isqrt(width*(j+1)-1))
        low=isqrt(j*width-1) if j else 0
        digits.append(2*(high-low)+int(j==0))
    assert sum(digits)==bound
    # Pack every exact convolution coefficient into b-bit fields. Because the
    # coefficients sum to bound^d, no carry is possible in this power.
    bits=(bound**d).bit_length()
    poly=0
    for ct in digits[::-1]:poly=(poly<<bits)+ct
    result=poly**d
    mask=(1<<bits)-1
    result >>= bits*left
    nsum=0
    # Chunked bit unpacking avoids repeatedly shifting a very large integer.
    for start in range(0,length,64):
        take=min(length-start,64);shift=bits*take
        a=result&((1<<shift)-1);result>>=shift
        for _ in range(take):
            nsum+=a&mask;a>>=bits
    return nsum


def main():
    import sys
    if not __debug__:raise RuntimeError('Use ordinary Python without -O.')
    source=ROOT/'adaptive_band.json'; cfg=json.loads(source.read_text()); unit=cfg['scale'];h=cfg['h']
    alphs={r['m']:r['digits'] for r in json.loads((ROOT/'odd_radius.json').read_text())}
    assert unit>0 and h>=4
    used=set(v for item in cfg['stages'] for v in item['description'][1:])
    for modulus in sorted(used):allowed(alphs[modulus],modulus)
    # H <= first four high digits reciprocal bound, with each term rounded up.
    tail4=0
    for b in (1,2,3):
        for ds in product(range(4),repeat=4):
            t=b
            for digit in ds:t=5*t+digit
            tail4+=(unit+t-1)//t
    tail=(tail4*5*4**(h-4)+5**(h-4)-1)//5**(h-4)
    assert tail==cfg['tail_upper_scaled']
    old=1+3*(5**h-1)//4;added=0
    for row in cfg['stages']:
        k,*mods=row['description']
        assert k=='digits'
        M=prod(mods);A=prod(len(alphs[x]) for x in mods)
        assert (M,A)==(row['modulus'],row['allowed'])
        d,m=row['d'],row['m']; assert d>=1 and m>=1
        if d*(m//2)**2<M:
            assert row['bin_width']==0
            count=(2*m+1)**d
        else:
            w,j,n=(row[k] for k in ['bin_width','bin_start','bin_count'])
            assert w>0 and j>=0 and n>0 and (n-1)*w+d*(w-1)<4*M
            count=bucket_count(m,d,w,j,n)
        assert count==row['hits']
        size=(A*count+M-1)//M
        span=old-1;length=((4*m+1)**d-1)//2
        # Use the general old/new cardinality split directly: for each number r
        # of old terms, a common step is bounded by both participating spans.
        caps=[min(([span//(r-1)] if r>1 else [])+([length//(4-r)] if r<4 else [])) for r in range(1,5)]
        new_left=old+max(caps)+1;old=new_left+length
        mass=(2*size*unit)//(2*new_left+length)
        assert mass==row['mass_scaled']
        added+=mass
    gain=added-tail
    assert gain>0 and gain==cfg['gain_lower_scaled']
    print(json.dumps(dict(stages=len(cfg['stages']),h=h,checked_odd_alphabets=sorted(used),
        tail_upper_scaled=tail,added_lower_scaled=added,gain_lower_scaled=gain,unit=unit,
        certificate_sha256=hashlib.sha256(source.read_bytes()).hexdigest()),indent=2))
if __name__=='__main__':main()
