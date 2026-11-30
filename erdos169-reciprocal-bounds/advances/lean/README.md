# Lean reduction for the eight-digit product tail

The final statement `Erdos169ProductTail.five_numerical_transfer` concerns the board's extended nonnegative real function `OMA.S_erdos_169.f 5`. Assuming the 156-block witness supplies the four inputs in this theorem, it proves

    f(5) > 7.87231453950053493943730358777043.

The inputs concern a family of finite fibers: every fiber lies in [1,N], each is five-term-progression-free, every nonzero fiber has at least C elements, and the zero fiber's reciprocal mass is at least 7.87231453851504853641384102723189. The file `TailArithmetic.lean` gives the literal witness constants N and C. A common cardinality-maximizing fiber suffices for all nonzero indices. Constructing these fibers from the complete 156-block input and proving the four input hypotheses in Lean remain open formalization tasks. The fixed integer values are checked externally in the [original product-tail package](https://github.com/darbybailey/open-math-agents/tree/40a74e7ca71416420df2fdb92e235d7cad51aa41/erdos169-reciprocal-bounds).

`ProductTail.lean` proves the product construction for any progression length k ≥ 2. With stride b ≥ 2N and coordinates 1 ≤ x ≤ N, two digit increments differ by a multiple of b of absolute value strictly below b. Thus the digit increments are constant. The index progression must stay in a single fiber, and that fiber excludes the remaining positive step. The file also proves the harmonic transfer from the finite fibers to the board supremum.

`FiveTail.lean` proves there are 65,535 nonzero indices and that they form part of the five-term-progression-free greedy base-five digit set. For every nonzero index j the proof uses C/(N(2j+1)) as a lower bound on its contribution. The scaled integer sum of individually rounded-down payments is

    98548640302346256053854653524702938 / 10^44.

`TailArithmetic.lean` evaluates the numerator by kernel reduction. The printed axiom reports can be inspected during replay. The board definitions are reproduced in `OMAStatements/S_erdos_169.lean`, and `GreedyFive.lean` is the earlier greedy-digit lemma.

## Replay

From a Mathlib project with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, run

    lake env bash /path/to/lean/check.sh

The script compiles in a temporary folder and removes it after the run. This reduction verifies a fixed-length construction, while Erdős 169 asks about a limit as the progression length tends to infinity.
