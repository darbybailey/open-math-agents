"""Check coverage at every grid point and compute each line bound in integers."""
import json
import os
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent

def verify():
    data = json.loads((HERE / 'line_weights.json').read_text())
    q = data['q']
    rows = data['rows']
    diagonals = data['diagonals']
    scale = data['scale']
    assert (q, data['k'], scale, len(rows), len(diagonals)) == (34, 4, 1000000, 17, 34)
    def fold(i):
        return min(i, q-1-i)
    for i in range(q):
        for j in range(q):
            a, b = fold(i), fold(j)
            t = min(a,b)
            cover = rows[a][b] + rows[b][a] + diagonals[abs(i-j)][t] + diagonals[abs(i+j-q+1)][t]
            assert cover >= scale
    lengths = [q] * len(rows) + list(range(q, 0, -1))
    lines = []
    for l, w in zip(lengths, rows + diagonals, strict=True):
        assert len(w) == (l+1)//2 and all(type(x) is int and 0 <= x <= scale for x in w)
        lines.append([w[min(j,l-1-j)] for j in range(l)])
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'check_lines'
        subprocess.run([os.getenv('CXX','c++'), '-O2', '-std=c++20', str(HERE/'check_lines.cpp'), '-o', str(binary)], check=True)
        cases = lines + [[1] * q]
        inputs = '\n'.join(' '.join(map(str,[len(w), *w])) for w in cases)
        results = list(map(int,subprocess.check_output([binary],input=inputs,text=True).splitlines()))
    multiplicity = [4] * 17 + [2] + [4] * 33
    total = sum(m*v for m,v in zip(multiplicity,results[:-1],strict=True))
    assert results[-1] == 20
    lower = json.loads((HERE/'lower.json').read_text())
    points = set(lower['points'])
    assert lower['side'] == q and lower['k'] == 4 and len(points) == len(lower['points'])
    assert all(type(z) is int and 0 <= z < q*q for z in points)
    tested = 0
    for x in range(q):
        for y in range(q):
            for dx in range((q-1)//3+1):
                for dy in range(-((q-1)//3),(q-1)//3+1):
                    if dx == 0 and dy <= 0:
                        continue
                    if x+3*dx >= q or not 0 <= y+3*dy < q:
                        continue
                    tested += 1
                    assert not all((x+i*dx)*q+y+i*dy in points for i in range(4))
    return {'grid_lower':len(points),'tested_progressions':tested,'maximum_line_size':results[-1], 'line_types':len(lines),'weighted_total':total,
            'scale':scale,'grid_upper':total//scale}

if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
