"""An exact lower bound using translated centers for a row's quadratic radius."""
from itertools import accumulate, groupby, product
from math import prod

def runs(allowed):
    for _,items in groupby(enumerate(sorted(allowed)),lambda pair:pair[1]-pair[0]):
        values=[value for _,value in items]
        yield values[0],values[-1]+1

def lower_prefix(row, step, center, power_bytes):
    m=row['m']; n=row['d']-1; base=3*m+1+m%2
    cutoff=2*m-(base+1)//2
    bucket=[(x-m-center)**2//step for x in range(2*m+1) if x%2==0 or x>cutoff]
    hist=[0]*(max(bucket)+1)
    for j in bucket: hist[j]+=1
    upper=len(bucket)**n
    word=(upper.bit_length()+7)//8
    data=b''.join(a.to_bytes(word,'little') for a in hist)
    length=n*(len(hist)-1)+1
    raw=power_bytes(data,n,length*word)
    prefix=[0,*accumulate(int.from_bytes(raw[k:k+word],'little') for k in range(0,len(raw),word))]
    assert prefix[-1]==upper
    return prefix

def by_top(row, settings, power_bytes):
    m=row['m']; n=row['d']-1; M=prod(row['radices'])
    step=max(1,row['step']//16)
    prefix=lower_prefix(row,step,settings['lower_center'],power_bytes); size=len(prefix)-1
    allowance=n*(step-1)
    intervals=[(q*M-settings['offset'],end*M-settings['offset']) for q,end in runs(settings.get('quotients',row['selection']['allowed']))]
    result=[]
    for z in range(-m,m+1):
        sq=(z-settings['top_center'])**2
        count=0
        for low,high in intervals:
            start=max(0,min(size,-((sq-low)//step)))
            stop=max(0,min(size,-((sq+allowance-high)//step)))
            if stop>start: count+=prefix[stop]-prefix[start]
        result.append(count)
    return result

def mass_change(row,settings,alph,old_gain,unit,helpers):
    m,d=row['m'],row['d'];B=3*m+1+m%2
    top=B**(d-1);low_width=2*m*(top-1)//(B-1)
    M=prod(row['radices']); S=prod(len(alph[str(q)]) for q in row['radices'])
    old=helpers.count_by_top(row,row['step'])
    assert old[0]+2*sum(old[1:])==row['hits']
    new=by_top(row,settings,helpers.power_bytes)
    old_upper=new_lower=0
    for z,new_count in zip(range(-m,m+1),new):
        low=row['start']+(m-z)*top
        numerator=unit*S*old[abs(z)]
        old_upper+=(numerator+M*low-1)//(M*low)
        new_lower+=unit*S*new_count//(M*(low+low_width))
    return new_lower-old_upper-old_gain

def small_control(helpers):
    checked=0
    for m,n,s in [(3,2,2),(4,2,3),(5,3,2)]:
        B=3*m+1+m%2;axis=[x-m for x in range(2*m+1) if x%2==0 or x>2*m-(B+1)//2]
        for low_center,top_center,off in [(-2,1,-3),(1,-1,6),(2,2,10)]:
            row={'m':m,'d':n+1,'step':16*s,'radices':[9],'selection':{'allowed':[0,1,3,4,8]}}
            settings={'lower_center':low_center,'top_center':top_center,'offset':off}
            observed=by_top(row,settings,helpers.power_bytes)
            for z,ct in zip(range(-m,m+1),observed):
                direct=0
                for v in product(axis,repeat=n):
                    bucket=sum((x-low_center)**2//s for x in v)
                    l=(z-top_center)**2+bucket*s+off;u=l+n*(s-1)
                    if all(k in row['selection']['allowed'] for k in range(l//9,u//9+1)):
                        true=(z-top_center)**2+sum((x-low_center)**2 for x in v)+off
                        assert true//9 in row['selection']['allowed']
                        direct+=1
                assert direct==ct
            checked+=1
    return checked

def verify_high(quotients):
    allowed=set(quotients)
    assert len(allowed)==len(quotients)
    for a,b,c in product(allowed,repeat=3):
        second=c-2*b+a
        if second<=0 or second%2 or (b-a-second//2)%2: continue
        fourth=a-3*b+3*c
        assert fourth not in allowed or b-3*c+3*fourth not in allowed
