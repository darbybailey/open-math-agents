"""Recreate the residue alphabets and ordered products of the original witness."""
from pathlib import Path
import json
import hashlib
import sys

root = Path(sys.argv[1])

def read(name, expected):
    raw = (root / name).read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError(f"Unexpected digest for {name}")
    return json.loads(raw)

alphabets = read('alphabets.json', 'dd865408481e2cbf8344af8e57639bf0cc4264d53447319ab82bd00a1661d0d0')
witness = read('witness.json', '10a01ed0c51a79403544a7423cc5043f5014919cfc428bf934d00de4ee50c73b')
if len(sys.argv) == 3 and sys.argv[2] == "masks":
    print("""import Rules
namespace Erdos169Residues
structure Stage where
  radices : List Nat
  high : List Int
  offset : Nat
  deriving DecidableEq

def witnessRows : List Stage := [""")
    print(',\n'.join(f"  ⟨{r['radices']},{r['selection']['allowed']},{r['selection']['offset']}⟩" for r in witness['stages']))
    print("]\nend Erdos169Residues")
    sys.exit(0)

print("""namespace Erdos169Residues
structure Rule where
  q : Nat
  digits : List Nat
  deriving DecidableEq

def rules : List Rule := [""")
print(',\n'.join(f'  ⟨{q},{ds}⟩' for q, ds in alphabets.items()))
print("]\n\ndef stages : List (List Nat) := [")
print(',\n'.join('  '+str(row['radices']) for row in witness['stages']))
print("]\nend Erdos169Residues")
