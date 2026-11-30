# Lean proofs for the product construction

`ProductTail.lean` proves the progression-freeness and harmonic-sum transfer for a family of finite fibers with separated coordinates. The final declaration `Erdos169ProductTail.product_floor_le_f` bounds the board's function from the individual fiber hypotheses. `GreedyFive.lean` proves the base-five digit alphabet has no nonconstant five-term progression.

`TailArithmetic.lean` checks the 65,535 nonzero payments of the earlier eight-digit construction by kernel reduction. It gives a scaled integer sum of 98548640302346256053854653524702938 at scale 10^44. The source of the fiber hypotheses is the [156-block certificate](https://github.com/darbybailey/open-math-agents/tree/40a74e7ca71416420df2fdb92e235d7cad51aa41/erdos169-reciprocal-bounds). Establishing the inner support, progression-freeness, cardinality and reciprocal mass directly in Lean remains a separate task.

Use Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the Mathlib project run `lake env bash /path/to/lean/check.sh`. The 64-digit computation accompanies the [refined certificate](../f5/).
