"""Replay the reciprocal-sum verification bundle in a temporary directory."""
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    raise SystemExit("Replay requires standard Python with assertions enabled.")

def run(script):
    return subprocess.run([sys.executable, str(script)], check=True, text=True,
                          stdout=subprocess.PIPE).stdout

def read(path):
    return json.loads(path.read_text())

with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    parity = work / "f5-parity"
    shutil.copytree(root / "f5-parity", parity)
    if json.loads(run(parity / "verify.py")) != read(parity / "result.json"):
        raise ValueError("The 156-block construction differs from the primary receipt.")
    oriented = read(parity / "oriented_result.json")
    report = run(parity / "oriented_replay.py")
    if oriented["common_lower_32"] not in report:
        raise ValueError("Directed harmonic replay did not return the expected floor.")
    print("PASS — 156 blocks, independent harmonic bounds")
    print("f(5) >", oriented["common_lower_32"])
    print("Gain over the full greedy sum >", oriented["common_gain_over_full_greedy_32"])
    templates = json.loads(run(root / "digit-templates" / "check_templates.py"))
    if templates["eight_label_masks_excluded"] != 495:
        raise ValueError("Digit template certificate differs.")
    shutil.copytree(root / "f5", work / "f5")
    f5 = work / "f5"
    fresh = json.loads(run(f5 / "check_splice.py"))
    if fresh != read(root / "f5/verified.json"):
        raise ValueError("The independent stage sums differ from the saved receipt.")
    (f5 / "verified.json").write_text(json.dumps(fresh))
    run(f5 / "check_head.py")
    if read(f5 / "absolute.json") != read(root / "f5/absolute.json"):
        raise ValueError("Finite-prefix reciprocal certificate differs.")
    independent = json.loads(run(f5 / "independent.py"))
    if independent != read(root / "f5/adaptive_audit.json"):
        raise ValueError("Polynomial-recurrence or infinite-greedy check differs.")
    if independent["total_lower_32"] != "7.87230515201912672763396140683380":
        raise ValueError("Wrong total lower bound.")
    print("PASS — 100 stages, two count implementations, four checked digit alphabets")
    print("f(5) >", independent["total_lower_32"])
    print("Gain over the full greedy sum >", independent["gain_over_greedy_lower_32"])
    from fractions import Fraction
    stages = read(f5 / "adaptive_band.json")["stages"]
    head = read(f5 / "absolute.json")
    after_13 = Fraction(head["greedy_head_lower_scaled"] +
                        sum(row["mass_scaled"] for row in stages[:13]), head["unit"])
    if after_13 <= Fraction("7.87230489966142617354060255454501"):
        raise ValueError("Shortened 13-stage bound failed.")
    if "--extras" in sys.argv:
        for folder, script, expected in [
            ("finite_edits", "verify.py", "results.json"),
            ("asymptotic", "verify_layers.py", "layer_audit.json"),
        ]:
            shutil.copytree(root / folder, work / folder)
            run(work / folder / script)
            if read(work / folder / expected) != read(root / folder / expected):
                raise ValueError("Auxiliary check failed in " + folder)
            print("PASS —", folder)

        run(work / "asymptotic" / "check_quadratic.py")
        if read(work / "asymptotic/quadratic_controls.json") != read(root / "asymptotic/quadratic_controls.json"):
            raise ValueError("Quadratic control census differs.")
        print("PASS — quadratic controls")
