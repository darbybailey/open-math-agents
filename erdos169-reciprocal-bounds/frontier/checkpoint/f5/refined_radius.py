"""Exact counts by the leading digit for the original and refined radius bins."""
from ctypes import CDLL, POINTER, Structure, byref, c_int, c_size_t, c_ulong, c_void_p, create_string_buffer
from ctypes.util import find_library
from itertools import accumulate, groupby, product
from math import prod
from os import environ

class MPZ(Structure):
    _fields_ = [('capacity', c_int), ('size', c_int), ('limbs', c_void_p)]

def load_gmp():
    """Optional integer-power accelerator. The fallback is Python's exact pow."""
    name = find_library('gmp') if not environ.get('ERDOS169_PURE_PYTHON') else None
    if not name:
        return None
    try:
        lib = CDLL(name)
        ptr = POINTER(MPZ)
        for function, args in {
            'init': [ptr], 'clear': [ptr], 'pow_ui': [ptr, ptr, c_ulong],
            'import': [ptr,c_size_t,c_int,c_size_t,c_int,c_size_t,c_void_p],
            'export': [c_void_p,POINTER(c_size_t),c_int,c_size_t,c_int,c_size_t,ptr]
        }.items():
            call = getattr(lib, '__gmpz_'+function)
            call.argtypes = args
            call.restype = None
        return lib
    except (OSError, AttributeError):
        return None
GMP = load_gmp()

def power_bytes(data, power, output_length):
    if GMP is None:
        return (int.from_bytes(data,'little')**power).to_bytes(output_length,'little')
    value = MPZ()
    GMP.__gmpz_init(byref(value))
    try:
        GMP.__gmpz_import(byref(value),len(data),-1,1,0,0,data)
        GMP.__gmpz_pow_ui(byref(value),byref(value),power)
        target = create_string_buffer(output_length)
        used = c_size_t()
        GMP.__gmpz_export(target,byref(used),-1,1,0,0,byref(value))
        return target.raw
    finally:
        GMP.__gmpz_clear(byref(value))

def bands(allowed, modulus, offset, step, d):
    """Half-open intervals of admissible sums of quantized squared digits."""
    result = []
    for _, group in groupby(enumerate(sorted(allowed)),lambda item:item[1]-item[0]):
        values=[value for _,value in group]
        lower=-((offset-modulus*values[0])//step)
        upper=(modulus*(values[-1]+1)-1-offset-d*(step-1))//step+1
        if lower < upper:
            result.append((lower,upper))
    return result

def count_by_top(row, step):
    m,d=row['m'],row['d']
    base=3*m+1+m%2
    cutoff=2*m-(base+1)//2
    hist=[0]*(m*m//step+1)
    for x in range(2*m+1):
        if x>cutoff or x%2==0:
            hist[(x-m)**2//step]+=1
    degree=d-1
    total=sum(hist)**degree
    word=(total.bit_length()+7)//8
    data=b''.join(x.to_bytes(word,'little') for x in hist)
    size=degree*(len(hist)-1)+1
    powered=power_bytes(data,degree,word*size)
    prefix=[0,*accumulate(int.from_bytes(powered[pos:pos+word],'little')
                          for pos in range(0,len(powered),word))]
    assert prefix[-1]==total
    sel=row['selection']
    runs=bands(sel['allowed'],prod(row['radices']),sel['offset'],step,d)
    counts=[]
    for z in range(m+1):
        j=z*z//step
        counts.append(sum(prefix[max(0,min(size,h-j))]-prefix[max(0,min(size,l-j))]
                          for l,h in runs))
    return counts

def refined_step(row):
    return max(1,row['step']//16)

def compute(row, alph, unit):
    m,d=row['m'],row['d'];base=3*m+1+m%2
    coarse=count_by_top(row,row['step'])
    fine=count_by_top(row,refined_step(row))
    assert coarse[0]+2*sum(coarse[1:])==row['hits']
    low_upper=2*m*(base**(d-1)-1)//(base-1)
    top_weight=base**(d-1)
    modulus=prod(row['radices'])
    alphabet_size=prod(len(alph[str(r)]) for r in row['radices'])
    gain=0
    for z in range(-m,m+1):
        extra=max(0,fine[abs(z)]-coarse[abs(z)])
        upper=row['start']+(m-z)*top_weight+low_upper
        gain+=unit*extra*alphabet_size//(modulus*upper)
    union_count=max(fine[0],coarse[0])+2*sum(max(f,c) for f,c in zip(fine[1:],coarse[1:]))
    return {'uniform_gain_scaled':gain, 'union_hits_lower':union_count}

def check_small():
    cases=0
    for m,d,step in [(3,3,2),(5,3,3),(6,4,5),(8,3,4)]:
        base=3*m+1+m%2
        axis=[x-m for x in range(2*m+1) if x%2==0 or x>2*m-(base+1)//2]
        for offset in [0,5,9]:
            row={'d':d,'m':m,'radices':[11],'selection':{'allowed':[0,1,3,4,7],'offset':offset}}
            computed=count_by_top(row,step)
            for z in range(m+1):
                direct=0
                for v in product(axis,repeat=d-1):
                    j=sum(x*x//step for x in (*v,z)); lo=j*step+offset;hi=lo+d*(step-1)
                    direct+=all(q in row['selection']['allowed'] for q in range(lo//11,hi//11+1))
                assert direct==computed[z]
            cases+=1
    return cases
