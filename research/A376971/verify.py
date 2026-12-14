"""Compare the two enumerations, reconstruct the layer polynomial and test its bounds."""
import collections
from pathlib import Path

def require(x):
    if not x:
        raise ArithmeticError('verification failed')

def table(file):
    values = [list(map(int,t.split())) for t in Path(file).read_text().splitlines()]
    require([i for i,x in values] == list(range(1,319)))
    return dict(values)

def polynomial():
    pts = [(x,y) for y in range(3) for x in range(y+1)]
    terms = collections.Counter()
    for mask in range(1,64,2):
        s = {u for i,u in enumerate(pts) if mask & (1 << i)}
        component = {(0,0)}
        for _ in pts:
            component |= {(x,y) for x,y in s if any(abs(x-u)+abs(y-v)==1 for u,v in component)}
        if s==component:
            terms[sum(1 if x==y==0 else 4 if x==0 or x==y else 8 for x,y in s)]+=1
    return terms

def main():
    a = table('a376971_318.txt')
    for name in ('first.txt','second.txt'):
        require(a == table(name))
    p = polynomial()
    require(p == {1:1,5:1,9:2,13:1,17:2,21:3,25:1})
    f = [1]
    for k in range(1,45):
        f.append(sum(c*f[k-d] for d,c in p.items() if k>=d))
    for m in (50,94):
        for k in range((317-m)//6+1):
            require(a[m+6*k]-a[m+1+6*k] >= f[k])
        print(m, 'last index k, bound and gap', k, f[k], a[m+6*k]-a[m+1+6*k])
    require(all((a[n]>a[n-1])==(n%6==0) for n in range(62,319)))
    print('257 comparisons, ties', [n for n in range(62,319) if a[n]==a[n-1]])
    print('318',a[318])
    print('PASS')
if __name__=='__main__':
    main()
