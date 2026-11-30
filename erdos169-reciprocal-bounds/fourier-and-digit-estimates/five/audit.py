"""Independently audit the selected radius intervals and exact row increments."""
import argparse
from bisect import bisect_left, bisect_right
from itertools import accumulate
import json
from math import prod
from pathlib import Path

import verify

def audit(frontier, rules):
    rows, alph, params, prior, centered, radius = verify.data(frontier)
    gains = []
    for rule in rules:
        idx = rule["row"]-1
        row, par = rows[idx], params[idx]
        m, dim = row["m"], row["d"]-1
        base = 3*m+1+(m%2)
        step = max(1,row["step"]//16)
        mod = prod(row["radices"])
        density_num = prod(len(alph[str(x)]) for x in row["radices"])
        cc = rule.get("lower_center",par["lower_center"])
        hh = rule.get("top_center",par["top_center"])
        # Determine accepted intervals by scanning elementary cells in increasing
        # radius order, independently of the verifier's per-mask interval merge.
        pieces = []
        for mask in rule["masks"]:
            allowed = set(mask)
            for a in allowed:
                for b in allowed:
                    for curvature in range(1, (max(allowed)-min(allowed))//4+1):
                        slope = b-a-curvature
                        assert slope%2 or any(
                            a+slope*t+curvature*t*t not in allowed for t in (2,3,4))
        qmax = max(max(mask, default=-1) for mask in rule["masks"])
        opened = None
        for q in range(qmax+2):
            for lo, mask in zip(rule["cuts"],rule["masks"]):
                p = q*mod+lo
                if q in mask:
                    if opened is None:
                        opened = p
                elif opened is not None:
                    pieces.append((opened,p-1))
                    opened = None
        assert opened is None
        buckets = [((x-m)-cc)**2//step for x in range(2*m+1)
                   if not(x%2) or x+(base+1)//2>2*m]
        freq = [0]*(max(buckets)+1)
        for k in buckets:
            freq[k] += 1
        # Independent byte-field width, even when the count is a power of two.
        word = (pow(len(buckets),dim).bit_length()//8)+1
        block = b''.join(v.to_bytes(word,'little') for v in freq)
        length = dim*max(buckets)+1
        blob = radius.power_bytes(block,dim,word*length)
        pref = [0,*accumulate(int.from_bytes(blob[i:i+word],'little')
                              for i in range(0,len(blob),word))]
        assert pref[-1] == len(buckets)**dim
        positions = range(0,length*step,step)
        old_counts = centered.by_top(row,par,radius.power_bytes)
        top_unit = base**dim
        lower_width = sum(2*m*base**i for i in range(dim))
        old = new = 0
        for z, old_count in zip(range(-m,m+1),old_counts):
            square = (z-hh)**2
            count = 0
            for a,b in pieces:
                low = bisect_left(positions, a-square)
                high = bisect_right(positions, b-square-dim*(step-1))
                if low<high:
                    count += pref[high]-pref[low]
            den = mod*(row['start']+(m-z)*top_unit+lower_width)
            old += old_count*density_num*verify.UNIT//den
            new += count*density_num*verify.UNIT//den
        gains.append(new-old)
    return gains

if __name__ == '__main__':
    if not __debug__: raise SystemExit("Use ordinary Python with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frontier',type=Path,nargs='?',
                        default=verify.HERE.parent.parent/'frontier')
    args = parser.parse_args()
    rules = json.loads((verify.HERE/'parameters.json').read_text())
    result = json.loads((verify.HERE/'result.json').read_text())
    gains = audit(args.frontier,rules)
    assert [r['row'] for r in rules] == result['rows']
    assert gains == result['increments_scaled'] and sum(gains) == result['total_gain_scaled']
    print(f"PASS: {len(rules)} exact row increments agree.")
