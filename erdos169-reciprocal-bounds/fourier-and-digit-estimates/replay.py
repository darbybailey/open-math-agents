"""Replay the supplement from the repository or the extracted offline package."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
PREVIOUS = ROOT.parent / "frontier"


def check(path, *args, receipt=None):
    output = subprocess.check_output(
        [sys.executable, "-B", str(ROOT / path), *map(str, args)],
        text=True,
    )
    if receipt:
        expected = json.loads((ROOT / receipt).read_text())
        if json.loads(output) != expected:
            raise ValueError(f"Receipt mismatch for {path}")
    print(f"PASS {path}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="Also rebuild the preceding certificate and its checkpoint.")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run with assertions enabled.")
    for entry in (ROOT / "SHA256SUMS.txt").read_text().splitlines():
        digest, path = entry.split("  ", 1)
        if hashlib.sha256((ROOT / path).read_bytes()).hexdigest() != digest:
            raise ValueError(f"File checksum mismatch for {path}")
    if args.full:
        subprocess.run([sys.executable, "-B", str(PREVIOUS / "replay.py"), "--full"],
                       check=True)
    check("fourier/check_hierarchy.py", receipt="fourier/hierarchy.json")
    check("fourier/check_switches.py")
    check("growth/check_higher_degree.py")
    check("five/verify.py", PREVIOUS, receipt="five/result.json")
    check("five/audit.py", PREVIOUS)
    check("seven/verify_masks_precision.py", PREVIOUS, receipt="seven/masks_result.json")
    check("seven/audit.py", PREVIOUS, receipt="seven/audit_result.json")


if __name__ == "__main__":
    main()
