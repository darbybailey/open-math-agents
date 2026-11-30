# Erdős 169: Asymptotic estimates and a refined five-term construction

Darby Bailey McDonough, with AI assistance · Research manuscript and verification files

## Asymptotic result

Let f(k) be the supremum of reciprocal sums of sets of positive integers that avoid a nonconstant k-term arithmetic progression. The manuscript derives **f(k) ≥ c k^2.1366** for some absolute c>0 and all sufficiently large integers k. The deduction applies at arbitrarily large k. Its finite checks test proof components, and the complete asymptotic argument awaits independent external review and formalization.

The official question is whether f(k)/log W₂(k) tends to infinity. The estimate gives that conclusion if log W₂(k)=o(k^2.1366), including the case log W₂(k)=O(k²). The unrestricted comparison is still open. The project's earlier [Lean proof of the unit lower limit](../../erdos169-effective-lower-bounds/) has been recompiled against the board definitions.

1. [Gaps between regular quadratic values](asymptotic/Regular_quadratic_images.md). A Burgess character-sum estimate bounds the gaps between values of a quadratic modulo a composite integer. Combined with simultaneous approximation for large quadratic Weyl sums, this produces a digit alphabet with loss O(k^(−s)) for every fixed s<1/3. The last section gives a shorter route to the exponent 2.01.
2. [Higher-degree construction](asymptotic/Power_198.md) and [transfer of the improved exponent](asymptotic/Transfer.md). Apply the degree-doubling construction a fixed number of times, then translate and crop a dense progression-free interval to obtain the harmonic lower bound. The proof uses the [earlier three-band induction](../asymptotic/Quadratic_unwrapping.md). With the displayed rational parameters, degrees through 8 suffice for 32/15 and through 64 for 2.1366.
3. [Arithmetic audit](asymptotic/Audit.md) and [alternative quadratic argument](asymptotic/Quadratic_arc_localization.md). The independent prime-power check enumerates 105,215 primitive quadratics at moduli through 72. It confirms all 1,921,574 predicted regular residues. Run the scripts below to reproduce the tests.
4. [A condition on the critical colorings](asymptotic/Spectral_rigidity.md). If the established lower limit of one is attained along a sequence, every critical coloring on that sequence must become uniform in each fixed Gowers norm. A persistent bias would improve the coefficient. A verified classification at a single progression length supplies examples but cannot establish a persistent bias.

## Fixed-k result

Two exact calculations for the 156-block construction with finer squared-radius counts and 64-digit outer indices give

**f(5) > 7.87231469526672607132499916282522.**

The gain over the previously published floor is greater than 0.00000015576619113188769557505479. The gain over the full classical greedy construction is greater than 0.00000981178547683611558460687193. Most of the improvement comes from counting more valid vectors inside the first 64 blocks. The 4^64−1 nonzero copies are verified in groups of equal leading digits with two independent bounds on their reciprocal weight.

[Finite construction and replay instructions](f5/README.md) · [Numerical receipt](f5/result.json) · [Download the standalone finite certificate](F5_Refined_Product_Tail.zip)

## Formal status

[Product-tail Lean files](lean/). The numerical transfer concerns the earlier eight-digit extension with 65,535 added copies. Its hypotheses describe the inner fibers' support, progression-freeness, cardinality and base mass. A full formalization must still prove these from the inner 156-block witness. The 64-digit bound above uses the independent exact computations.

## Reproduction

Use standard Python 3 with assertions enabled.

    python3 f5/verify.py
    python3 asymptotic/check_regular_images.py
    python3 asymptotic/check_regular_lifts.py
    python3 asymptotic/check_degree.py
    python3 asymptotic/check_transfer.py
    python3 asymptotic/verify_spectra.py

The finite certificate defines maximizing shifts and orientations by finite choice. The two mass calculations give independently attained lower endpoints for the same specified construction. The deposit claims no priority. See [Erdős Problem 169](https://www.erdosproblems.com/169), [Brandes, Chen and Shparlinski](https://doi.org/10.4171/RMI/1495) and the Burgess references in the quadratic manuscript.
