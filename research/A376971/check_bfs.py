"""Compare the three-track transfer with full component searches through weight 28.

Place bfs.cpp, check_bfs.py and prefix.py together. Then run python3 check_bfs.py.
"""
from pathlib import Path
from subprocess import check_call, check_output
import sys
import tempfile

assert __debug__
here = Path(__file__).resolve().parent
if not (here / 'prefix.py').exists():
    sys.path.insert(0, str(here / 'deliver'))
import prefix
assert __debug__
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d) / 'bfs')
    check_call(['c++', '-std=c++17', '-O3', str(here / 'bfs.cpp'), '-o', exe])
    lines = check_output([exe], text=True).splitlines()
actual = {}
for line in lines:
    family, w, sig, total = map(int, line.split())
    actual[family,w,str(sig).zfill(3)] = total
expected = {(f,w,s): value for f, heights in enumerate(([0],[2,3]))
            for w,row in enumerate(prefix.counts(heights)) for s, value in row.items()}
assert len(lines) == len(actual) == len(expected) == 464
assert actual == expected
print('PASS. Direct enumeration agrees with all 464 transfer counts.')
