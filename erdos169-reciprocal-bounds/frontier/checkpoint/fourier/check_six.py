"""Enclose the Fourier peak at every real frequency for the 1131-site character template."""
from fractions import Fraction as F
import json
from math import isqrt
from pathlib import Path

D=524288
SCALE=10**20
P=113
N=1131

def atan_interval(v,terms=24):
    """Alternating arctangent series at 1/v."""
    a=sum(F((-1)**j,(2*j+1)*v**(2*j+1)) for j in range(terms))
    b=a+F((-1)**terms,(2*terms+1)*v**(2*terms+1))
    return min(a,b),max(a,b)

def rotation(grid,pi_lo,pi_hi):
    lo,hi=2*pi_lo/grid,2*pi_hi/grid
    c_lo=1-hi**2/2+lo**4/24-hi**6/720
    c_hi=1-lo**2/2+hi**4/24
    s_lo=lo-hi**3/6+lo**5/120-hi**7/5040
    s_hi=hi-lo**3/6+hi**5/120
    c=int(c_lo*SCALE);s=int(s_lo*SCALE)
    assert 0<c and 0<s and c*c+s*s<=SCALE*SCALE
    assert c_hi*SCALE-c<2 and s_hi*SCALE-s<2
    return c,s

def cosines():
    low5,high5=atan_interval(5)
    low239,high239=atan_interval(239)
    pi_lo=16*low5-4*high239
    pi_hi=16*high5-4*low239
    assert 3<pi_lo<pi_hi<F(22,7)
    c,s=rotation(2*D,pi_lo,pi_hi)
    x,y=SCALE,0
    table=[]
    for _ in range(2*D):
        table.append(x)
        x,y=(x*c-y*s)//SCALE,(x*s+y*c)//SCALE
    return table,pi_lo,pi_hi

def small_rotations(grid,limit,pi_lo,pi_hi):
    """Positive powers of the fine-grid root, with directed rounding."""
    c,s=rotation(grid,pi_lo,pi_hi)
    x,y=SCALE,0
    ca=[];sa=[]
    for _ in range(limit+1):
        ca.append(x);sa.append(y)
        x,y=(x*c-y*s)//SCALE,(x*s+y*c)//SCALE
    return ca,sa

def actual_word(mask,squares):
    return [(2*((mask>>(n//P))&1)-1 if n%P==0 else
             (-1)**n * (1 if n%P in squares else -1)) for n in range(N)]

def fine_grid(cells,masks,table,squares,pi_lo,pi_hi):
    factor=1024
    span=factor//2+1
    limit=565*span
    cr,sr=small_rotations(D*factor,limit,pi_lo,pi_hi)
    maxval=arg=0
    for mask in masks:
        w=actual_word(mask,squares)
        for d in range(1,(N-1)//5+1):
            for a in range(N-5*d):
                assert any(w[a+t*d]!=w[a] for t in range(1,6))
        # Half-frequency modulation converts the alternating bulk to chi(n).
        modulated=[sign*(-1)**n for n,sign in enumerate(w)]
        for j in cells:
            factors=[]
            for m in range(1,566):
                a=modulated[565+m];b=modulated[565-m]
                q=(2*j*m)%(2*D)
                factors.append((m,a+b,a-b,table[q],table[(q-D//2)%(2*D)]))
            for delta in range(-span,span+1):
                real=modulated[565]*SCALE*SCALE;imag=0
                for m,u,v,c,s in factors:
                    k=m*delta
                    x=cr[abs(k)];y=sr[abs(k)] if k>=0 else -sr[-k]
                    if u:real+=u*(c*x-s*y)
                    if v:imag+=v*(s*x+c*y)
                norm2=real*real+imag*imag
                if norm2>maxval:
                    maxval,arg=norm2,j*factor+delta
    coarse_error=F(10*(2*D),SCALE)
    local_error=F(5*(limit+1),SCALE)
    error=N*(coarse_error+local_error+coarse_error*local_error)
    root=isqrt(maxval)
    return factor,arg,F(root,SCALE**2)-error,F(root+1,SCALE**2)+error

def run():
    table,pi_lo,pi_hi=cosines()
    period=2*D
    squares={x*x%P for x in range(1,P)}
    assert P%4==1 and len(squares)==56 and P-1 in squares
    character=[(2*a-P,1 if a in squares else -1) for a in range(1,57)]
    repetitions=[P*(2*r-9) for r in range(5)]
    # Kouril and Paul, section 10. Compare the published block with the quadratic character.
    seed='01111001000001011110111001111101101110100011101001010011'
    first_block=seed+''.join('0' if x=='1' else '1' for x in reversed(seed))
    assert [2*int(x)-1 for x in first_block]==[(-1)**n*(1 if n in squares else -1) for n in range(1,113)]
    allowed=[all(any((bits>>(a+t*d)&1)!=(bits>>a&1) for t in range(1,6))
                 for d in (1,2) for a in range(11-5*d)) for bits in range(2048)]
    assert sum(allowed)==1776
    eps=F(5*period,SCALE)
    error=1120*(2*eps+eps**2)+22*eps
    assert error<F(1,1000000)
    gate=114  # Any grid point skipped below is below 114 plus the explicit evaluation error.
    maximum=frequency=glue=visited=0
    cell_maxima={}; word_maxima=[0]*2048
    for j in range(D//2+1):
        first=2*sum(sign*table[(j*i)%period] for i,sign in character)
        second=2*sum(table[(j*i)%period] for i in repetitions)
        bulk=first*second
        if abs(bulk)+11*SCALE**2<gate*SCALE**2:continue
        visited+=1
        x=[];y=[]
        for k in range(11):
            angle=(2*j*P*(k-5))%period
            sign=(-1)**k
            x.append(sign*SCALE*table[angle])
            y.append(sign*SCALE*table[(angle-D//2)%period])
        real=bulk-sum(x);imag=-sum(y);previous=0; cell_max=0
        for i in range(2048):
            bits=i^(i>>1)
            if i:
                change=bits^previous;position=change.bit_length()-1
                delta=2 if bits&change else -2
                real+=delta*x[position];imag+=delta*y[position]
            previous=bits
            if allowed[bits]:
                mag=real**2+imag**2
                if mag>cell_max:cell_max=mag
                if mag>word_maxima[bits]:word_maxima[bits]=mag
                if mag>maximum:maximum,frequency,glue=mag,j,bits
        cell_maxima[j]=cell_max
    root=isqrt(maximum)
    assert F(root,SCALE**2)-error>gate+error
    lower=(F(root,SCALE**2)-error)/N
    spread=sum((n-565)**2 for n in range(N))
    interpolation=pi_hi**2*spread/(2*D**2)
    # The coarse-cell error guarantees every continuous maximizer is in these cells.
    margin=F(23,10000)
    assert interpolation+2*error+F(1,SCALE**2)<margin
    assert F(root,SCALE**2)-margin>gate+2*error
    cutoff=(root-23*SCALE**2//10000)**2
    cells=[j for j,v in cell_maxima.items() if v>=cutoff]
    masks=[i for i,v in enumerate(word_maxima) if v>=cutoff]
    assert cells==[222758,222759,222760] and masks==[683,1706], (cells,masks)
    assert int(f'{masks[0]:011b}'[::-1],2)==masks[1]
    factor,fine_arg,fine_low,fine_high=fine_grid(cells,masks,table,squares,pi_lo,pi_hi)
    lower=max(lower,fine_low/N)
    upper=(fine_high+interpolation/(factor*factor))/N
    assert upper<F(1062,10000)
    unit=10**12
    low=lower*unit;high=upper*unit
    def decimal(x):return f'{x//unit}.{x%unit:012d}'
    return dict(grid=D,integer_scale=SCALE,legal_glue_words=sum(allowed),
                retained_grid_points_in_half_period=visited,
                grid_candidate_index=frequency,grid_candidate_glue_bits=glue,
                possible_coarse_centers=cells,maximizing_glue_masks=masks,
                fine_grid=D*factor,fine_candidate_index=fine_arg,
                continuous_max_lower=decimal(low.numerator//low.denominator),
                continuous_max_upper=decimal(-(-high.numerator//high.denominator)))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use standard Python with assertions enabled.')
    answer=run()
    prev=Path(__file__).with_name('result.json')
    if prev.exists():assert answer==json.loads(prev.read_text())
    print(json.dumps(answer,indent=2))
