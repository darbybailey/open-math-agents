# Erdős 169: Five- and seven-term constructions and a test for the asymptotic question

This page records the earlier five- and seven-term constructions and their formalization status at the time of release. The [current results and verification package](../frontier/) include stronger finite bounds and the [later Lean polynomial-count theorem](../frontier/formal/).

Darby Bailey McDonough, with AI assistance.

Two finite constructions give the following strict lower bounds. Each downloadable archive contains its mathematical argument, input and exact-arithmetic verifier.

| Progression length | Certified lower bound for f(k) | Gain over the comparator | Verification |
|---:|---:|---|---|
| 5 | 7.87231661595905470380730292572720 | More than 0.00000192069232863248230376290198 over the [previous public floor](../advances/f5/) | [Proof and results](f5/) · [Standalone ZIP](Erdos169_Free_Leading_Digit.zip) |
| 7 | 13.49761344113912418802728920803509 | More than 0.00000403938715512234629774591189 over the complete greedy base-seven construction | [Proof and results](f7/) · [Standalone ZIP](Erdos169_Seven_Term_Oriented_Product.zip) |

At length five, modular carry restrictions are needed only on the lower coordinate digits. Once they are recovered, the leading coordinate is an ordinary integer progression. Allowing that coordinate its entire range increases the mass within the existing block boundaries. At length seven, a 100-digit greedy head is extended by 80 separated blocks. Allowing a full leading digit, choosing the orientation of the lower digits and using 64-digit outer indices improves the weight. A [shorter seven-term verification](seven/) proves an intermediate bound using the 80 blocks alone. No historical priority is asserted.

## What has been formalized

[The 156-block geometry in Lean](lean/) proves that the original five-term witness lies in its stated support and that no progression crosses between blocks. [The arithmetic of the radius filters in Lean](residues/) proves that a five-term affine progression of digit vectors accepted by the actual filters must be constant. The scalar digit lifting and the connection between the chosen bins and the radius filters are still needed to finish progression-freeness inside each row. The cardinality and harmonic lower bounds also await full Lean proofs. The numerical bounds in the table use the exact computational certificates.

## The asymptotic question

[Problem 169](https://www.erdosproblems.com/169) asks whether f(k)/log W₂(k) tends to infinity. The [earlier Lean result](../../erdos169-effective-lower-bounds/) establishes a lower limit of one. The [earlier manuscript](../advances/asymptotic/Regular_quadratic_images.md) and its [exponent calculation](../advances/asymptotic/Transfer.md) give a conditional route to divergence if log W₂(k) is o(k^2.1366).

The [uniform continuation estimate](continuations/Continuations.md) applies to every admissible prefix through N. Let rₖ(j) be the largest size of a k-progression-free subset of [1,j], and let Jₖ(N) = Σ_{j>N} rₖ(j)/[j(j+1)]. The greatest reciprocal mass that can still be added lies between (4/15)Jₖ(N) and Jₖ(N). For growing k the lower factor improves to 1−O(1/k), uniformly in both the cutoff and the prefix. At N=W₂(k) this gives an equivalent target for the full problem: the sum of rₖ(2ʰN)/(2ʰN) over h≥0 must grow faster than log N. That growth estimate remains open.

A [separate manuscript proof](audit/Automatic_sets.md) shows that for each fixed k≥3, every k-progression-free set recognized by a finite automaton in a fixed integer base admits a strict improvement by a finite set. The finite set can preserve any sufficiently long prescribed prefix of that automaton's set.

The [mixed-product estimate](rank/Palette_products.md) bounds what can be gained by repeating and combining blocks whose supplied densities are at most one half. Optimizing over all products can at most double the area under the one-block density curve. The constant two is sharp for this method. A separate implication applies when log W₃(k)/log W₂(k) has lower limit at least 1+ε, for 0≤ε≤1/2. Then the lower limit of f(k)/log W₂(k) is at least 1+ε/6. The color-number hypothesis is open. These are manuscript results.

Three supporting experiments narrow the remaining question.

- [Fixed-length cutoffs](audit/Fixed_length_cutoffs.md) quantify the additional uniform information needed to deduce the limit from a fixed-k density estimate. [Spectral controls](ratio/Uniform_avoiders.md) exhibit long avoiding colorings with small fixed-order Gowers norms on subprogressions. Neither gives the missing estimate at the critical length.
- [Grid certificate](grid/Weighted_grid.md) bounds the maximum size of a four-term-progression-free subset of a 34×34 grid between 406 and 618, lowering the project's previous upper bound of 680.
- [Abstract path models](amplification/Sparse_critical_paths.md) distinguish progression avoidance from equal spacing on the integer line. An [exact order test](amplification/Integer_order.md) shows that at most 60 of 192 prescribed paths in one model can simultaneously be increasing integer arithmetic progressions.

The unconditional divergence remains open. The finite archives are reproducible with standard Python 3. The grid bound additionally requires a C++20 compiler. Lean replay commands and the pinned Mathlib version are in the linked directories.
