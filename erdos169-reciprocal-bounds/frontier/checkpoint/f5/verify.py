"""Verify the combined five-term certificate offline using ordinary Python 3."""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import json
import subprocess
import sys

import check_shift
import compact_tail
import class_resolved
import refined_radius
import residue_shift

HERE=Path(__file__).resolve().parent
SCALE=10**60
BASELINE_SHA='de59ce13f741b0b7110ebc4eb6361c77286dd99f7a802daf4c9fa50f1d8e774d'

def read(path):
    return json.loads(path.read_text())

def floor_decimal(x, places=32):
    n=x.numerator*10**places//x.denominator
    return f'{n//10**places}.{n%10**places:0{places}d}'

def compute(root, receipts_only):
    old=read(root/'result.json')
    data=root/'f5-parity'
    rows=read(data/'witness.json')['stages']
    alphabet=read(data/'alphabets.json')
    shift=read(HERE/'shift_receipt.json')
    fine=read(HERE/'radius_receipt.json')
    assert len(rows)==len(fine)==shift['examined']==len(shift['row_deltas_scaled'])==156
    assert shift['scale']==SCALE
    resolved = {r['row']:r['extra_by_shift'] for r in (json.loads(line) for line in (HERE/'class_resolved.jsonl').read_text().splitlines())}
    assert all(1<=number<=32 and len(values)==3 for number,values in resolved.items())
    combined=uniform=biased_rows=0
    for number,(row,entry,deltas) in enumerate(zip(rows,fine,shift['row_deltas_scaled']),1):
        if not receipts_only:
            assert entry==refined_radius.compute(row,alphabet,SCALE)
            assert deltas==residue_shift.gain(row,alphabet,SCALE)
            if number%20==0: print(f'Checked {number}/156 rows',file=sys.stderr,flush=True)
        g=entry['uniform_gain_scaled']
        first=alphabet[str(row['radices'][0])]
        smallest=min(sum(v%3==r for v in first) for r in range(3))
        biased=max(deltas)+(g*3*smallest)//len(first)
        if number in resolved:
            by_class=resolved[number]
            if not receipts_only: assert by_class==class_resolved.compute(row,alphabet,SCALE)
            biased=max(biased,*(raw+extra for raw,extra in zip(deltas,by_class)))
        uniform+=g;combined+=max(g,biased)
        biased_rows+=biased>g
    tail=compact_tail.compute(root,fine[-1]['union_hits_lower'])
    low=min(Fraction(old[k]) for k in ['inner_six_moment_floor_32','inner_second_moment_floor_32'])
    new=low+Fraction(combined,SCALE)+Fraction(tail['tail_endpoint_scaled'],tail['scale'])
    public=Fraction(old['combined_common_floor_32'])
    floor=Fraction(floor_decimal(new))
    assert public<floor<new
    return {'five_term_strict_floor':floor_decimal(new),'previous_floor':str(old['combined_common_floor_32']),
            'gain_over_previous_floor':floor_decimal(new-public),'rows':len(rows),'biased_rows':biased_rows,
            'uniform_increment_scaled':uniform,'joint_inner_increment_scaled':combined,
            'inner_increment_scale':SCALE,'tail':tail,
            'resolved_rows':len(resolved),'direct_class_top_controls':class_resolved.check_small(),
            'direct_product_control':compact_tail.check_small(),'direct_radius_boxes':refined_radius.check_small(),'direct_shift_controls':check_shift.check()}

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--skip-baseline',action='store_true',help='use the baseline receipts from the hash-checked archive')
    parser.add_argument('--receipts-only',action='store_true',help='audit the included arithmetic receipts without replaying large row counts')
    args=parser.parse_args()
    if not __debug__: raise SystemExit('Use Python with assertions enabled.')
    path=HERE/'baseline.zip'
    assert sha256(path.read_bytes()).hexdigest()==BASELINE_SHA
    with TemporaryDirectory() as tmp:
        root=Path(tmp)
        with ZipFile(path) as archive: archive.extractall(root)
        if not args.skip_baseline and not args.receipts_only:
            emitted=json.loads(subprocess.check_output([sys.executable,str(root/'verify.py')],text=True))
            assert emitted==read(root/'result.json')
        result=compute(root,args.receipts_only)
    if (HERE/'result.json').exists(): assert result==read(HERE/'result.json')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
