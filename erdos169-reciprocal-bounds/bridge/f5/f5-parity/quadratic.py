"""Integer polynomial counts and folded harmonic lower bounds."""

def coefficients(counts, degree):
    bound=sum(counts)**degree
    width=(bound.bit_length()+7)//8
    poly=int.from_bytes(b''.join(c.to_bytes(width,'little') for c in counts),'little')
    n=degree*(len(counts)-1)+1
    raw=(poly**degree).to_bytes(width*n,'little')
    arr=[int.from_bytes(raw[i:i+width],'little') for i in range(0,len(raw),width)]
    assert sum(arr)==bound
    return arr

def intervals(bounds,mask,M,offset,step,d):
    # Each bin encloses the true squared norm in [j*step,j*step+d*(step-1)].
    runs=[]
    for j in range(bounds):
        a=(j*step+offset)//M;b=(j*step+d*(step-1)+offset)//M
        if (mask>>a)&((1<<(b-a+1))-1)==(1<<(b-a+1))-1:
            if runs and runs[-1][1]==j:runs[-1]=(runs[-1][0],j+1)
            else:runs.append((j,j+1))
    return runs

def harmonic(counts, radii, conv_lower, runs, d, m, start, length, size, modulus, scale, radix=None):
    # Average reciprocal weight, first over the radial shift, then over paired z and -z.
    prefix=[0]
    for c in conv_lower:prefix.append(prefix[-1]+c)
    marginal=0;hits=0
    B=4*m+1 if radix is None else radix
    top=B**(d-1);center2=2*start+length
    for j,(multiplicity,r) in enumerate(zip(counts,radii)):
        if not multiplicity:continue
        count=sum(prefix[max(0,min(len(conv_lower),b-j))]-prefix[max(0,min(len(conv_lower),a-j))] for a,b in runs)*multiplicity
        hits+=count
        # Remaining digits are invariant under simultaneous reversal of sign,
        # even with the top digit fixed; Jensen is valid on the fractional-shift mean.
        marginal+=scale*count*size*2*center2//(modulus*(center2**2-(2*top*r)**2))
    return hits,marginal
