"""Project the original published witness to its block starts, dimensions and half-widths."""
import hashlib
import json
import sys
from pathlib import Path

DIGEST = "10a01ed0c51a79403544a7423cc5043f5014919cfc428bf934d00de4ee50c73b"
raw = Path(sys.argv[1]).read_bytes()
if hashlib.sha256(raw).hexdigest() != DIGEST:
    raise SystemExit("Expected the original 156-block witness.json.")
data = json.loads(raw)
assert data["h"] == 62 and len(data["stages"]) == 156
lines = [f"  ⟨{row['start']}, {row['m']}, {row['d']}⟩" for row in data["stages"]]
text = """import TailArithmetic

namespace Erdos169OriginalBlocks

structure Row where
  start : Nat
  m : Nat
  dim : Nat
  deriving DecidableEq

/-- Projection of witness.json, retaining each original start, m, and dimension. -/
def rows : List Row := [
""" + ",\n".join(lines) + "\n]\n\nend Erdos169OriginalBlocks\n"
sys.stdout.write(text)
