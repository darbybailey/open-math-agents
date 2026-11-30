"""Independently enumerate small boxes with unrestricted most-significant digit."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'f5-parity'))
from radial_mass import conditional

def run():
    cases=[]
    # For each scalar AP, decode it and examine its three second differences
    # in each coordinate. At least one omitted low digit is present up top.
    for m,d in ((4,2),(4,3),(6,2)):
        b=3*m+1+(m%2)
        sieve=tuple(x for x in range(2*m+1) if x>2*m-(b+1)//2 or x%2==0)
        assert len(sieve)<2*m+1
        cells={sum(x*b**i for i,x in enumerate(word)):word
               for low in product(sieve,repeat=d-1)
               for z in range(2*m+1) for word in [(*low,z)]}
        hits=0;max_val=max(cells)
        for a,first in cells.items():
            for second in cells:
                step=second-a
                if step<=0 or a+4*step>max_val:continue
                others=[cells.get(a+t*step) for t in (2,3,4)]
                if None in others:continue
                matrix=[first,cells[second],*others]
                assert all(matrix[t][i]-2*matrix[t+1][i]+matrix[t+2][i]==0
                           for i in range(d) for t in range(3))
                hits+=1
        cases.append([m,d,len(cells),hits])
    m=4;d=4;b=13;start=7000;step=3
    low=[z for z in range(-m,m+1) if z+m>2*m-(b+1)//2 or (z+m)%2==0]
    bands=[(4,9),(10,13)];unit=10**30
    hits,floor,ceil=conditional(start,d,m,b,low,step,bands,4,9,unit,tilt=True,free_top=True)
    cells=[(*v,z) for v in product(low,repeat=d-1) for z in range(-m,m+1)
           if any(a<=sum(j*j//step for j in (*v,z))<e for a,e in bands)]
    mass=sum(Fraction(1,start+sum((m-j)*b**i for i,j in enumerate(w))) for w in cells)*Fraction(4,9)
    assert hits==len(cells) and floor<=unit*mass<=ceil
    return {'small_box_controls':cases,'small_harmonic_controls':hits}
if __name__=='__main__': print(run())
