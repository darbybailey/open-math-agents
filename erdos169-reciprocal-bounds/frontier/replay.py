"""Replay the numerical assertions and compare independently computed receipts."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CHECKS = {
    "five": ("five/verify.py", "five/result.json"),
    "seven": ("seven/verify.py", "seven/result.json"),
    "seven-audit": ("seven/audit.py", "seven/audit_result.json"),
    "minimum": ("spectrum/minimum.py", "spectrum/minimum.json"),
    "maximum": ("checkpoint/fourier/check_six.py", "checkpoint/fourier/result.json"),
}

def check_files():
    for line in (ROOT / "SHA256SUMS.txt").read_text().splitlines():
        digest, name = line.split("  ", 1)
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Checksum mismatch for {name}")

def run_component(name):
    script, receipt = CHECKS[name]
    command = [sys.executable, str(ROOT / script)]
    if name == "five":
        command.append(str(ROOT / "checkpoint/f5"))
    computed = json.loads(subprocess.check_output(command, cwd=ROOT, text=True))
    if computed != json.loads((ROOT / receipt).read_text()):
        raise ValueError(f"Receipt mismatch for {name}")
    return name

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=tuple(CHECKS), help="Replay one numerical component.")
    parser.add_argument("--full", action="store_true", help="Also rebuild the preceding numerical checkpoint.")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Use standard Python with assertions enabled.")
    check_files()
    if args.full:
        subprocess.run([sys.executable, str(ROOT / "checkpoint/replay.py")], check=True)
    jobs = [args.only] if args.only else list(CHECKS)
    with ThreadPoolExecutor(max_workers=2) as workers:
        for name in workers.map(run_component, jobs):
            print(f"{name} passed", flush=True)

if __name__ == "__main__":
    main()
