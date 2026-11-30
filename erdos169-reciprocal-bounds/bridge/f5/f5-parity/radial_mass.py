"""Exact conditional reciprocal moments on a radial digit block.

Each coordinate can choose one reflection, applied to all members of that
block. Averaging these orientations preserves the radial count and proves a
deterministic choice attaining at least the lower bound calculated here.
"""
from itertools import accumulate, product
from math import prod

def frequencies(axis,step):
    maximum = max(map(abs,axis))
    bucket_count = maximum**2//step + 1
    arrays = [[0]*bucket_count for k in range(4)]
    magnitudes = [dict() for j in range(bucket_count)]
    for z in axis:
        j = z*z//step
        for k, array in enumerate(arrays):
            array[j] += z**(2*k)
        magnitudes[j][abs(z)] = magnitudes[j].get(abs(z),0) + 1
    return arrays,magnitudes

def prefixes(arrays,n):
    # Kronecker multiplication is exact because all coefficients are
    # nonnegative and each coefficient is bounded by the sum of coefficients.
    exponents=[(n,0,0,0),(n-1,1,0,0),(n-1,0,1,0),(n-2,2,0,0),
               (n-1,0,0,1),(n-2,1,1,0),(n-3,3,0,0)]
    results=[]
    size=(len(arrays[0])-1)*n+1
    for row in exponents:
        if min(row)<0:
            results.append([0]*(size+1))
            continue
        bound=prod(sum(pol)**k for pol,k in zip(arrays,row) if k)
        word=(bound.bit_length()+7)//8
        value=1
        for pol,k in zip(arrays,row):
            if k:
                packed=int.from_bytes(b''.join(x.to_bytes(word,'little') for x in pol),'little')
                value*=packed**k
        data=value.to_bytes(size*word,'little')
        counts=[int.from_bytes(data[i:i+word],'little') for i in range(0,len(data),word)]
        if sum(counts)!=bound:
            raise ArithmeticError('Coefficient-sum mismatch')
        results.append([0,*accumulate(counts)])
    return results

def prefixes_single(counts,moment,n):
    if not sum(moment):return [0]*(2+n*(len(counts)-1))
    bound=sum(counts)**(n-1)*sum(moment)
    width=(bound.bit_length()+7)//8
    def pack(v):
        return int.from_bytes(b''.join(k.to_bytes(width,'little') for k in v),'little')
    coef=pack(counts)**(n-1)*pack(moment)
    data=coef.to_bytes((n*(len(counts)-1)+1)*width,'little')
    vals=[int.from_bytes(data[i:i+width],'little') for i in range(0,len(data),width)]
    assert sum(vals)==bound
    return [0,*accumulate(vals)]

def conditional(start,d,m,B,axis,step,runs,chosen,total,unit,order=3,tilt=False,free_top=False):
    """Return two-sided bounds at scale unit on the harmonic shift/orientation average.

    The pair encloses the construction average (in tilt mode the upper endpoint
    is deliberately loose). No upper bound on the optimizing shift is claimed.
    The true maximum is at least the left endpoint. The upper endpoint has no
    significance for the maximum. 'runs' are disjoint half-open histogram ranges.
    """
    if order!=3 or d<4 or len(axis)!=len(set(axis)) or B<=2*m or m<=0 or step<1:
        raise ValueError('Invalid axes or moment order')
    if min(axis)<-m or max(axis)>m or start<1:raise ValueError('Invalid digit range or positive block endpoint')
    n=d-1
    arrays,group=frequencies(axis,step)
    counts=prefixes(arrays,n)
    if tilt:
        # Conditioning on absolute values, each allowed sign law is either
        # symmetric or concentrated at the positive representative. Hence
        # the sum of all centered (unreflected) lower digits has nonnegative
        # moments of every order and its even moments dominate symmetric ones.
        aset=set(axis)
        if not all(-v in aset for v in aset if v<0):
            raise ValueError('tilt requires pointwise sign dominance')
        mean=[0]*len(arrays[0])
        group=[{} for _ in group]
        for z in axis:
            j=z*z//step;mean[j]+=z
        for z in (range(-m,m+1) if free_top else axis):
            group[z*z//step][z]=1
        assert min(mean)>=0
        first=prefixes_single(arrays[0],mean,n)
        sumweight=sum(B**i for i in range(n))
    p1,p2,p3=(sum(B**(2*k*i) for i in range(n)) for k in (1,2,3))
    top=B**n
    width=2*m*(B**d-1)//(B-1)
    center=2*start+width
    # Absolute maximum of the signed lower-coordinate contribution in twice-integer units.
    radius=2*m*(top-1)//(B-1)
    xmin=center-2*m*top
    if radius>=xmin or chosen<=0 or chosen>total:
        raise ValueError('Bad radius or set size')
    lower=0; nbranches=0; hits=0
    for j,magnitudes in enumerate(group):
        if not magnitudes:continue
        c=[]
        for pre in counts:
            end=len(pre)-1
            c.append(sum(pre[min(end,max(0,b-j))]-pre[min(end,max(0,a-j))] for a,b in runs))
        N,s2,s4,s22,s6,s42,s222=c
        if N==0:continue
        v2=4*p1*s2
        v4=16*(p2*s4+3*(p1*p1-p2)*s22)
        v6=64*(p3*s6+15*(p1*p2-p3)*s42+15*(p1**3-3*p1*p2+2*p3)*s222)
        if tilt:
            end=len(first)-1
            mean=2*sumweight*sum(first[min(end,max(0,b-j))]-first[min(end,max(0,a-j))] for a,b in runs)
        else:
            mean=0
        for a,number in magnitudes.items():
            hits+=N*number
            # Equal-probability signs on the most significant digit. The 2
            # from reciprocal of doubled locations cancels the sign average.
            xs=[center-2*a*top] if tilt else [center-2*a*top,center+2*a*top]
            for x in xs:
                y=x*x
                numerator=((N*y+v2)*y+v4)*y+v6
                numerator+=mean*x*y**2
                lower+=unit*chosen*number*(2 if tilt else 1)*numerator//(total*x*y**3)
                nbranches+=1
    # The truncated even geometric series lies between (1−tau^8) times
    # the infinite reciprocal average and that average, tau=radius/xmin.
    num=(lower+nbranches)*xmin**8
    den=xmin**8-radius**8
    upper=-(-num//den)
    if tilt:
        # Bounding each denominator x−T below by x−radius shows the
        # harmonic construction average is at most its unperturbed
        # value times xmin/(xmin−radius). All retained corrections to
        # that unperturbed value are nonnegative before rounding.
        upper=-(-((lower+nbranches)*xmin)//(xmin-radius))
    return hits,lower,upper

def selftest():
    from fractions import Fraction as F
    for axis in [[-2,-1,0,1,2],[-2,0,1,2]]:
        d=4;m=2;b=7;start=1000;step=2;runs=[(2,5),(7,9)];unit=10**32
        h,lo,hi=conditional(start,d,m,b,axis,step,runs,3,7,unit)
        cells=[xs for xs in product(axis,repeat=d)
               if any(a<=sum(x*x//step for x in xs)<c for a,c in runs)]
        assert h==len(cells)
        full=F()
        for xs in cells:
            for eps in product([-1,1],repeat=d):
                full+=F(1,start+sum((m+s*x)*b**i for i,(s,x) in enumerate(zip(eps,xs))))
        full=full*F(3,7*2**d)
        assert lo<=unit*full<=hi,(lo,float(full*unit),hi)
    axis=[-1,0,1,2];d=4;m=2;b=7;start=1000;step=2;runs=[(2,5),(7,9)];unit=10**32
    h,lo,hi=conditional(start,d,m,b,axis,step,runs,3,7,unit,tilt=True)
    cells=[xs for xs in product(axis,repeat=d) if any(a<=sum(x*x//step for x in xs)<c for a,c in runs)]
    true=F(3,7)*sum(F(1,start+sum((m-x)*b**i for i,x in enumerate(xs))) for xs in cells)
    assert lo<=true*unit<=hi
if __name__=='__main__':selftest()
