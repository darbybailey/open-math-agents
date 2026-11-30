"""Replay the 64-row shifted-center improvement against the accompanying checkpoint."""
import argparse
from contextlib import contextmanager
from fractions import Fraction
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from io import BytesIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import centered

HERE=Path(__file__).resolve().parent
UNIT=10**60
PRIOR_MANIFEST='44f31ecdd4bc1f4d260d00107451c1f45779c6e0198ae18601f48477813d3415'
PRIOR_FLOOR='7.87231667253636738264028637519856'

@contextmanager
def previous_files(path):
    """Accept checkpoint/f5, a top-level checkpoint folder, or either archive."""
    if path.is_dir():
        for candidate in (path,path/'f5',path/'checkpoint'/'f5'):
            manifest=candidate/'SHA256SUMS.txt'
            if manifest.is_file() and sha256(manifest.read_bytes()).hexdigest()==PRIOR_MANIFEST:
                yield candidate
                return
        raise ValueError('Could not identify the expected f5 checkpoint directory.')
    with TemporaryDirectory() as tmp, ZipFile(path) as z:
        names=[p for p in z.namelist() if p.rsplit('/',1)[-1]=='SHA256SUMS.txt']
        manifest=next((p for p in names if sha256(z.read(p)).hexdigest()==PRIOR_MANIFEST),None)
        if manifest is None: raise ValueError('Could not identify the expected f5 checkpoint archive.')
        out=Path(tmp); prefix=manifest[:-len('SHA256SUMS.txt')]
        content=z.read(manifest);(out/'SHA256SUMS.txt').write_bytes(content)
        for line in content.decode().splitlines():
            _,name=line.split('  ',1)
            assert Path(name).name==name
            (out/name).write_bytes(z.read(prefix+name))
        yield out

def old_gain(i,row,alph,fine,shift,resolved):
    g=fine[i]['uniform_gain_scaled'];ds=shift[i]
    first=alph[str(row['radices'][0])]
    minimum=min(sum(a%3==j for a in first) for j in range(3))
    branches=[g,max(ds)+g*3*minimum//len(first)]
    if i+1 in resolved:branches.extend(a+b for a,b in zip(ds,resolved[i+1]))
    return max(branches)

def decimal_lower(x, places=32):
    n=x.numerator*10**places//x.denominator
    return f'{n//10**places}.{n%10**places:0{places}d}'

def run(path):
    with previous_files(path) as base:
        manifest=(base/'SHA256SUMS.txt').read_bytes()
        assert sha256(manifest).hexdigest()==PRIOR_MANIFEST
        for line in manifest.decode().splitlines():
            digest,name=line.split('  ',1)
            assert sha256((base/name).read_bytes()).hexdigest()==digest
        mspec=spec_from_file_location('checked_radius_helpers',base/'refined_radius.py')
        helpers=module_from_spec(mspec);mspec.loader.exec_module(helpers)
        with ZipFile(BytesIO((base/'baseline.zip').read_bytes())) as archive:
            rows=json.loads(archive.read('f5-parity/witness.json'))['stages']
            alph=json.loads(archive.read('f5-parity/alphabets.json'))
        load=lambda name:json.loads((base/name).read_text())
        original=load('result.json')
        assert original['five_term_strict_floor']==PRIOR_FLOOR
        fine=load('radius_receipt.json');shift=load('shift_receipt.json')['row_deltas_scaled']
        resolved={r['row']:r['extra_by_shift'] for r in map(json.loads,(base/'class_resolved.jsonl').read_text().splitlines())}
        gains=[old_gain(i,r,alph,fine,shift,resolved) for i,r in enumerate(rows)]
        assert sum(gains)==original['joint_inner_increment_scaled'] and UNIT==original['inner_increment_scale']
        controls=centered.small_control(helpers)
        settings=json.loads((HERE/'parameters.json').read_text())
        assert [s['row'] for s in settings]==list(range(1,65))
        increments=[]
        for s in settings:
            i=s['row']-1
            assert all(isinstance(s[key],int) for key in ['row','lower_center','top_center','offset'])
            assert all(isinstance(q,int) for q in s['quotients'])
            centered.verify_high(s['quotients'])
            change=centered.mass_change(rows[i],s,alph,gains[i],UNIT,helpers)
            increments.append(max(0,change))
        extra=Fraction(sum(increments),UNIT);joint=Fraction(PRIOR_FLOOR)+extra
        result={'strict_five_term_floor':decimal_lower(joint),'previous_floor':PRIOR_FLOOR,
                'gain_over_previous_floor':decimal_lower(extra),'gain_scaled':sum(increments),'scale':UNIT,
                'improved_rows':sum(v>0 for v in increments),'rows_checked':len(settings),
                'small_direct_models':controls,'increments_scaled':increments}
        assert Fraction(result['strict_five_term_floor'])<joint
        return result

if __name__=='__main__':
    if not __debug__: raise SystemExit('Use ordinary Python with assertions enabled.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkpoint',type=Path,nargs='?',default=HERE.parent/'checkpoint'/'f5')
    args=parser.parse_args();result=run(args.checkpoint)
    if (HERE/'result.json').exists(): assert result==json.loads((HERE/'result.json').read_text())
    print(json.dumps(result,indent=2))
