# Quadratic residue filters of the 156-block witness

The input uses five odd composite radices: 9, 39, 63, 81 and 99. The kernel checks every triple of permitted digits for each actual radix. Three consecutive values of an integer quadratic determine the next two. If all five values survive, the first three are equal modulo that radix. Since the radix is odd, it divides both nonconstant coefficients. The theorem `shifted_mixed_rule` iterates this argument through an arbitrary ordered list of the recorded radices, including repetitions. It works for either sign of the coefficients and any fixed translation of the filter.

The 156-block witness has an additional filter on the quotient of the squared radius plus its recorded offset by the full mixed modulus. `masks_checked` checks all 156 high masks, their radix data and positivity and oddness of their full products. `witness_row_forbids_quadratic` proves that a five-term quadratic with even linear coefficient and positive quadratic coefficient cannot satisfy the low and high filters together.

The squared Euclidean radii along an affine integer vector progression form a quadratic with these coefficients unless the vector step is zero. `accepted_vector_progression_constant` makes this consequence precise for all 156 recorded stages, in any dimension. To apply it to the integer row sets in the numerical certificate, one still needs the coordinate-digit lifting lemma, the link from the chosen quantized radius bins to the exact filters, and the cardinality and mass estimates. The results concern finite constructions at k=5.

`project.py` extracts both input tables from the original `f5-parity/alphabets.json` and `f5-parity/witness.json`, validating SHA-256 hashes before extraction. `check.sh` reproduces the complete generated files, compiles all modules in an empty directory and prints the axioms of the main theorems. In a Lean 4.33.1 Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474`, run:

    lake env bash check.sh /path/to/f5-parity
