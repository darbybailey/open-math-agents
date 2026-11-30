"""Independent sixth-moment replay of the chosen f(5) radial masks."""
import argparse,json
from fractions import Fraction as F
from pathlib import Path
from itertools import groupby,product,combinations_with_replacement
from math import prod
from radial_mass import conditional,selftest
HERE=Path(__file__).resolve().parent
def pack_ranges(numbers):
    return [(p[0],p[-1]+1) for _,it in groupby(enumerate(numbers),lambda uv:uv[1]-uv[0])
            for p in [[v for _,v in it]]]
def getruns(row,maximum,modulus):
    d,m,step=row['d'],row['m'],row['step'];end=d*(m*m//step)+1
    select=row['selection']
    if select['kind']=='interval':
        r=select['runs'];assert len(r)==1
        lo,hi=r[0]
        assert lo>=0 and hi>lo and (hi-lo-1)*step+d*(step-1)<4*modulus
        return r
    S=set(select['allowed']);off=select['offset']
    assert off==int(off) and 0<=off<modulus
    for u,v in product(S,repeat=2):
        for c in range(1,(max(S)-min(S))//4+1):
            if (v-u-c)%2==0 and all(u+(v-u-c)*t+c*t*t in S for t in [2,3,4]):
                raise ValueError(('quadratic survives',u,v,c))
    return pack_ranges(j for j in range(end) if
          all(v in S for v in range((j*step+off)//modulus,(j*step+d*(step-1)+off)//modulus+1)))
def check_gap(hulls,start,width):
    # For fixed nondecreasing occupied span choices, the inequalities on the
    # AP start can all hold at one integer d only if all pairwise intervals overlap.
    new=(start,start+width)
    for r in (1,2,3,4):
        for old in combinations_with_replacement(hulls,r):
            chain=(*old,*([new]*(5-r)))
            low=1; high=start+width
            for j in range(1,5):
                for i in range(j):
                    den=j-i
                    low=max(low,-((chain[i][1]-chain[j][0])//den))
                    high=min(high,(chain[j][1]-chain[i][0])//den)
            if low<=high:
                raise ValueError(('bridge span not excluded',chain,low,high))

def check_digits(alphabet):
    for b,values in alphabet.items():
        S=set(values)
        if b%2==0 or len(S)!=len(values) or not S<=set(range(b)):
            raise ValueError('invalid radius alphabet')
        # Evaluate polynomials directly, independently of the third difference.
        for a in S:
            for c in range(b):
                for slope in range(b):
                    if (c or slope) and all((a+slope*t+c*t*t)%b in S for t in (1,2,3,4)):
                        raise ValueError(('nonconstant quadratic',b,a,slope,c))
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('parameters',type=Path)
    parser.add_argument('alphabets',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--limit',type=int,default=None)
    parser.add_argument('--all-reflected',action='store_true')
    opt=parser.parse_args();selftest()
    spec=json.loads(opt.parameters.read_text());values=json.loads(opt.alphabets.read_text());alphabet={int(k):v for k,v in values.items()} if isinstance(values,dict) else {i['m']:i['digits'] for i in values}
    p=spec['h'];unit=spec['scale'];last=(3*(5**p-1))//4+1
    history=[]
    initial=sorted((1+sum(t*5**(p-2+i) for i,t in enumerate(dig)),
                   1+sum(t*5**(p-2+i) for i,t in enumerate(dig))+3*(5**(p-2)-1)//4)
                  for dig in product(range(4),repeat=2))
    used={b for r in spec['stages'] for b in r.get('radices',r.get('moduli',[]))}
    check_digits({b:alphabet[b] for b in used})
    total=upper=0;receipts=[]
    for row in spec['stages'][:opt.limit]:
        d,m=row['d'],row['m'];B=4*m+1
        axis=range(-m,m+1)
        radices=row.get('radices',row.get('moduli'));M=prod(radices);A=prod(len(alphabet[b]) for b in radices)
        if 'moduli' in row or spec.get('geometry')=='parity':
            B=3*m+1+(m%2)
            axis=[z for z in range(-m,m+1) if z+m>2*m-(B+1)//2 or (z+m)%2==0]
            if 'selection' not in row:
                j=row['bin_left']; l=row['bin_count']
                row=dict(row,step=row['bin_width'],selection=dict(kind='interval',runs=[[j,j+l]]))
        if row['step']==0:
            assert d*(m//2)**2 < M
            row=dict(row,step=m*m+1)
            runs=[(0,1)]
        else:
            runs=getruns(row,d*m*m,M)
        w=2*m*sum(B**i for i in range(d))
        caps=[min(([((last-1)//(r-1))] if r>1 else [])+([w//(4-r)] if r<4 else []))
              for r in range(1,5)]
        left=row.get('start',last+1+max(caps))
        assert left>last
        if 'start' in row:
            if len(history)>4:
                hulls=[(1,history[-5][1]),*history[-4:]]
            else:
                hulls=sorted(initial+history)
            check_gap(hulls,left,w)
        history.append((left,left+w))
        hit,lo,hi=conditional(left,d,m,B,axis,row['step'],runs,A,M,unit,tilt=opt.all_reflected,free_top=True)
        assert hit==row['hits'] and lo>=row['mass_scaled']
        last=left+w
        total+=lo;upper+=hi;receipts.append([lo,hi,hit])
        if len(receipts)%10==0:print('verified',len(receipts),flush=True)
    out=dict(h=p,scale=unit,rows=len(receipts),lower=total,upper_on_average=upper,stage_lower_upper_hits=receipts)
    opt.output.write_text(json.dumps(out,indent=1)+'\n')
    print(total/unit,(upper-total)/unit,flush=True)
if __name__=='__main__':main()
