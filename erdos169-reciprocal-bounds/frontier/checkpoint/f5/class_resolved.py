"""Refined-bin gain under a fixed residue class of the translation modulo three."""
from itertools import accumulate,product
from math import prod
from refined_radius import bands, power_bytes, refined_step


def counts(row,step):
    m,d=row['m'],row['d'];n=d-1;B=3*m+1+m%2
    ds=[z for z in range(-m,m+1) if (z+m)%2==0 or z+m>2*m-(B+1)//2]
    bins=m*m//step+1; size=n*(bins-1)+1
    word=((len(ds)**n).bit_length()+7)//8
    # There are two one-axis residues: a square is 0 or 1 modulo three.
    # The quotient of this polynomial's exponent by size is their unwrapped
    # sum. Its remainder is the summed radial-bin index, always below size.
    data=bytearray((size+bins)*word)
    for z in ds:
        idx=(size*(z*z%3)+z*z//step)*word
        value=int.from_bytes(data[idx:idx+word],'little')+1
        data[idx:idx+word]=value.to_bytes(word,'little')
    raw=power_bytes(bytes(data),n,(n+1)*size*word)
    lanes=[0,0,0]; stride=size*word
    for j in range(n+1):
        lanes[j%3]+=int.from_bytes(raw[j*stride:(j+1)*stride],'little')
    prefixes=[]
    for lane in lanes:
        bb=lane.to_bytes(stride,'little');prefixes.append([0,*accumulate(int.from_bytes(bb[i:i+word],'little') for i in range(0,stride,word))])
    assert sum(p[-1] for p in prefixes)==len(ds)**n
    sig=row['selection']; runs=bands(sig['allowed'],prod(row['radices']),sig['offset'],step,d)
    data=[]
    for z in range(m+1):
        j=z*z//step
        data.append([sum(p[min(size,max(0,h-j))]-p[min(size,max(0,l-j))] for l,h in runs) for p in prefixes]);
    return data


def compute(row,alph,scale):
    old=counts(row,row['step']); fine=counts(row,refined_step(row));m=row['m'];n=row['d']-1;B=3*m+1+m%2
    assert sum(old[0])+2*sum(sum(v) for v in old[1:])==row['hits']
    mods=row['radices'];assert mods[0]%3==0;M=prod(mods);first=alph[str(mods[0])];sr=[sum(a%3==r for a in first) for r in range(3)];suffix=prod(len(alph[str(r)]) for r in mods[1:]); top=B**n;w=2*m*(top-1)//(B-1); gains=[0,0,0]
    for z in range(-m,m+1):
        upper=row['start']+(m-z)*top+w
        for r,(a,b) in enumerate(zip(old[abs(z)],fine[abs(z)])):
            extra=max(0,b-a)
            for t in range(3): gains[t]+=scale*extra*3*suffix*sr[(r+z*z-t)%3]//(M*upper)
    return gains


def check_small():
    checked=0
    for m,d,step in [(4,3,2),(5,4,3),(6,4,4)]:
        row={'m':m,'d':d,'radices':[9],'selection':{'allowed':[0,1,3,4,7],'offset':3}}
        B=3*m+1+m%2;ds=[z for z in range(-m,m+1) if (z+m)%2==0 or z+m>2*m-(B+1)//2]; obs=counts(row,step)
        for z in range(m+1):
            direct=[0,0,0]
            for v in product(ds,repeat=d-1):
                j=sum(x*x//step for x in (*v,z));lo=j*step+3;hi=lo+d*(step-1)
                if all(q in row['selection']['allowed'] for q in range(lo//9,hi//9+1)):direct[sum(x*x for x in v)%3]+=1
            assert direct==obs[z];checked+=1
    return checked

if __name__=='__main__':
    import sys,json
    from pathlib import Path
    p=Path(sys.argv[1]);spec=json.loads((p/'witness.json').read_text());alpha=json.loads((p/'alphabets.json').read_text());assert check_small()==18
    for ix in map(int,sys.argv[2:]):print(json.dumps({'row':ix,'extra_by_shift':compute(spec['stages'][ix-1],alpha,10**60)}),flush=True)
