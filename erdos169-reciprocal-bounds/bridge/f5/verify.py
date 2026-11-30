"""Run the complete refined five-term certificate with ordinary Python 3."""
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
import json,subprocess,sys,tempfile

HERE=Path(__file__).resolve().parent
DATA=HERE/'f5-parity'
sys.path.insert(0,str(DATA))
from check_head import prefix
from moments_audit import baseline,dec
from prefix_complement import finite_prefix
from check_top import run as small_controls

def load(path):return json.loads(path.read_text())

def index_tail(data,alphabet,hits,depth=64,keep=5,unit=10**60):
    """Group by length and leading digits. Average each suffix before evaluating."""
    N=1+3*(5**data['h']-1)//4
    C=4**data['h']
    for row,count in zip(data['stages'],hits):
        m=row['m'];d=row['d'];b=3*m+1+m%2
        N=max(N,row['start']+2*m*(b**d-1)//(b-1))
        size=prod(len(alphabet[str(k)]) for k in row['radices'])
        modulus=prod(row['radices'])
        C+=(count*size+modulus-1)//modulus
    scaled=0;nindices=0
    for length in range(1,depth+1):
        top=min(keep,length)
        rem=length-top
        L=5**rem
        for digits in product(range(4),repeat=top):
            if not digits[0]:continue
            u=0
            for z in digits:u=5*u+z
            # E[j]=u*L+3*(L-1)/8, and reflected points have mean (N+1)/2.
            den=16*N*u*L+6*N*(L-1)+4*(N+1)
            scaled+=8*unit*C*4**rem//den
            nindices+=4**rem
    assert nindices==4**depth-1
    return N,C,Fraction(scaled,unit)


def alternate_tail(data,alphabet,hits,depth=64,keep=5,unit=10**60):
    """Independent lower bound. Use the largest suffix and its full point support."""
    sizes=[];ends=[1+sum(3*5**l for l in range(data['h']))]
    for row,count in zip(data['stages'],hits):
        mods=row['radices'];m=row['m'];d=row['d'];b=3*m+1+(m&1)
        ends.append(row['start']+sum(2*m*b**l for l in range(d)))
        mean=Fraction(count)
        for mod in mods:mean*=Fraction(len(alphabet[str(mod)]),mod)
        sizes.append(-(-mean.numerator//mean.denominator))
    C=4**data['h']+sum(sizes);N=max(ends)
    # First five digits cover the tree's first five levels explicitly.
    small=[0];tips=[0]
    for i in range(keep):
        tips=[5*a+j for a in tips for j in range(4)]
    small=[i for i in tips if i]
    val=sum(2*unit*C//(4*N*j+N+1) for j in small)
    top=[j for j in small if j>=5**(keep-1)]
    largest=0;pow5=1;copies=1
    for l in range(keep+1,depth+1):
        largest=5*largest+3;pow5*=5;copies*=4
        # Use reflected fibers as in the first check, here with the largest suffix.
        for j in top:val+=2*unit*C*copies//(4*N*(j*pow5+largest)+N+1)
    return N,C,Fraction(val,unit)


def run():
    if not __debug__:raise RuntimeError('Use ordinary Python with assertions enabled.')
    spec=load(DATA/'witness.json');alphabet=load(DATA/'alphabets.json')
    assert spec['h']==62 and len(spec['stages'])==156
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t)
        first=json.loads(subprocess.check_output([sys.executable,str(DATA/'verify.py')],text=True))
        tasks=[('oriented_six.py',[str(DATA/'witness.json'),str(DATA/'alphabets.json'),str(tmp/'six.json'),'--all-reflected']),
               ('check_second.py',[str(DATA/'witness.json'),str(DATA/'alphabets.json'),str(tmp/'two.json')])]
        for name,args in tasks:
            subprocess.run([sys.executable,str(DATA/name),*args],check=True,stdout=sys.stderr)
        result=certify(spec,alphabet,load(tmp/'six.json'),load(tmp/'two.json'))
    result['coarse_mass_check']=first['absolute_floor_32']
    result['small_controls']=small_controls()
    if (HERE/'result.json').exists():
        assert result==load(HERE/'result.json')
    print(json.dumps(result,indent=2))


def certify(data,alphabet,six,two):
    assert six['rows']==two['stages']==len(data['stages'])==len(six['stage_lower_upper_hits'])
    assert six['h']==two['h']==data['h'] and six['scale']==two['scale']==data['scale']
    counts=[p[2] for p in six['stage_lower_upper_hits']]
    assert counts==[r['hits'] for r in data['stages']]
    upper_greedy=baseline()+sum(Fraction(5,j*(j+1)**117) for j in (1,2,3))
    unit=data['scale'];h=data['h']
    base1=Fraction(prefix(h,128,unit)+six['lower'],unit)
    base2=finite_prefix(h)[0]+Fraction(two['total'],unit)
    N,C,t1=index_tail(data,alphabet,counts)
    N2,C2,t2=alternate_tail(data,alphabet,[r['hits'] for r in data['stages']])
    assert (N2,C2)==(N,C) and t1>=t2>0
    low=min(base1+t1,base2+t2)
    previous=Fraction('7.87231469526672607132499916282522')
    assert low>previous
    return dict(stages=len(counts),outer_digits=64,added_copies=4**64-1,inner_cardinality_floor=C,
                support_upper=N,inner_six_moment_floor_32=dec(base1,32),
                inner_second_moment_floor_32=dec(base2,32),
                tail_jensen_floor_32=dec(t1,32),tail_endpoint_floor_32=dec(t2,32),
                combined_common_floor_32=dec(low,32),increment_over_previous_floor_32=dec(low-previous,32),
                increment_over_full_greedy_32=dec(low-upper_greedy,32))
if __name__=='__main__':run()
