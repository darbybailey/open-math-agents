"""Independent Python layer transfer for the restricted Q0 coefficients."""
from collections import Counter
from pathlib import Path
from wide import CELLS, make_graph, make_layers

assert __debug__
states, graph = make_graph()
lookup = {s: i for i,s in enumerate(states)}
layers = make_layers()
AX = 1
N = 176
masks = [sum(s) for s in states]
terminal = [len(s) == 1 and (s[0] & AX) for s in states]
E = [0]*(N+1)
low = Counter()
for z in range(1, 6):
    discount = {m: 2*sum(1+x for i,(x,y) in enumerate(CELLS) if y==z and m>>i&1)
                for m,parts,w,h in layers}
    step = Counter()
    for mask, parts, w, h in layers:
        if h > z+1 or parts not in lookup:
            continue
        if z == 1 and any(mask>>i&1 and (x==y) for i,(x,y) in enumerate(CELLS)):
            continue
        step[lookup[parts], w-discount[mask], h==z+1] += 1
    for (s,n,hit),value in low.items():
        for j,w,h in graph[s]:
            if h <= z+1:
                step[j,n+w-discount[masks[j]],hit or h==z+1] += value
    low = step
    for (s,n,hit),value in low.items():
        if z < 5 and hit and terminal[s] and n<=N:
            E[n] += value
dp = [[0]*len(states) for _ in range(N+1)]
for (s,n,hit),value in low.items():
    if hit and n<=N:
        dp[n][s] += value
for n in range(1,N+1):
    for s,value in enumerate(dp[n]):
        if not value:
            continue
        if terminal[s]:
            E[n] += value
        for j,w,h in graph[s]:
            if n+w<=N:
                dp[n+w][j] += value
base = Path(__file__).parent
rows = [tuple(map(int,s.split())) for s in (base/'restricted.txt').read_text().splitlines()]
assert [0]+[r[2] for r in rows] == E
print('All 176 restricted axial counts agree.')
