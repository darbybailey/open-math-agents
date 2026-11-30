"""Replay both finite bounds and compare the two seven-term receipts."""
import json
from fractions import Fraction
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent

def replay(folder,script):
    output=subprocess.check_output([sys.executable,script],cwd=ROOT/folder,text=True)
    return json.loads(output)

def main():
    f5=replay('f5','verify.py')
    f7=replay('f7','verify.py')
    other=replay('f7','audit.py')
    assert other==json.loads((ROOT/'f7/audit_result.json').read_text())
    assert (other['precision'],other['N'],other['card'])==(f7['precision'],f7['supported_through'],f7['cardinality_floor'])
    assert Fraction(other['total'])>=Fraction(f7['common_floor'])
    spectral=replay('fourier','check_six.py')
    assert spectral==json.loads((ROOT/'fourier/result.json').read_text())
    print('k=6 maximal Fourier peak lies between',spectral['continuous_max_lower'],'and',spectral['continuous_max_upper'])
    print('f(5) >',f5['five_term_strict_floor'])
    print('f(7) >',f7['common_floor'])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run Python with assertions enabled.')
    main()
