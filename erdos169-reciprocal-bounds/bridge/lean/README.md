# Geometry of the original 156 blocks

The finite construction consists of a 62-digit greedy base-five head and 156 translated digit blocks. Every coordinate in row r ranges from 0 to 2m in the row's odd base B = 3m+1+(m mod 2). The file `generate_rows.py` reproduces the literal starts, dimensions and half-widths in `OriginalRows.lean` from the [original input](https://github.com/darbybailey/open-math-agents/blob/40a74e7ca71416420df2fdb92e235d7cad51aa41/erdos169-reciprocal-bounds/f5-parity/witness.json). The expected SHA-256 is `10a01ed0c51a79403544a7423cc5043f5014919cfc428bf934d00de4ee50c73b`.

`geometric_receipt` (in namespace `Erdos169OriginalBlocks`) checks all 156 row widths, the greedy-head width, and the largest endpoint by kernel reduction. `originalFiber_support` proves that every member of the original digit construction lies between 1 and the endpoint used by the preceding product-tail theorem. The result holds for any selection predicate on the digits of each row, including either orientation and any choice of radius filters. `original_head_free` proves progression-freeness for the head.

`OuterSplits.lean` and `MiddleSplits.lean` check the possible distributions between the old support and each new block. For one or four old terms, the old endpoint and the new block width suffice. For two or three old terms, the proof checks integer step bounds over every relevant tuple of old intervals. `Coverage.lean` proves every head point belongs to one of the sixteen initial intervals and that every preceding support interval embeds into the hull list used by the middle-split checks. The theorem `join_free` combines all four splits and covers every positive-step progression in the union of the past and a new row. The theorem `originalFiber_free_of_rows` inducts through all 156 joins and reduces progression-freeness of the entire fiber to progression-freeness within the individual selected rows.

`three_input_transfer` proves the board’s f(5) exceeds 7.87231453950053493943730358777043 under the three remaining hypotheses: progression-freeness inside each fiber, enough elements in each positive-index fiber, and the required reciprocal mass in the index-zero fiber. The stronger `rowwise_numerical_transfer` only assumes progression-freeness within each selected row in place of the whole-fiber premise. The masks, shift choices and harmonic-moment calculations have yet to be formalized here. The numerical conclusion is a fixed-k lower bound and is conditional.

From the same Lean 4.33.1 and Mathlib project as the preceding transfer (Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`), run

    lake env bash check.sh /path/to/previous/lean /path/to/f5-parity/witness.json

This compares the complete generated row table byte for byte, recompiles all imported project sources in a temporary directory, and prints the axioms of the principal theorems.
