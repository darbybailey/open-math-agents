# Five-term progression-free reciprocal sums with refined radius counts

Darby Bailey McDonough, with AI assistance.

A finite five-term-progression-free set has reciprocal sum greater than **7.87231667253636738264028637519856**. The new floor exceeds the project's previous five-term floor, 7.87231661595905470380730292572720, by more than 0.00000005657731267883298344947136. The asymptotic question in Erdős Problem 169 remains open.

## Offline verification

Run `python3 verify.py` with assertions enabled. Its default mode first replays the included baseline and then reconstructs all 156 new rows, the shift comparisons, both outer sums and the direct small-box controls. Python's standard library suffices. When available the verifier uses the system GMP library for integer polynomial powers. Setting `ERDOS169_PURE_PYTHON=1` selects Python integer powers. The optional `--receipts-only` mode checks the final arithmetic and small controls using the supplied row receipts.

The included `baseline.zip` is the exact public free-leading-digit certificate. Its SHA-256 is `de59ce13f741b0b7110ebc4eb6361c77286dd99f7a802daf4c9fa50f1d8e774d`. [Pinned source](https://github.com/darbybailey/open-math-agents/tree/8be3c7aee4c8d2ca4f6a26b2488f991016a7c6ec/erdos169-reciprocal-bounds/bridge/f5)

## Admissibility of the enlarged inner set

The baseline has 156 disjoint rows and a complete 62-digit greedy head. In a row the squared radius is R = Σzᵢ², its modulus is M and its high quotient is floor((R+o)/M). The allowed high-quotient set excludes the positive-curvature integer quadratics recovered from a nonconstant five-term progression by the baseline argument. Every shift of the permitted low-residue alphabet has the required quadratic exclusion property.

For any positive bin width s, put j = Σ floor(zᵢ²/s). The actual radius lies between sj and sj+d(s−1). Admit a bin only when **every** quotient from floor((sj+o)/M) through floor((sj+d(s−1)+o)/M) is allowed. Use the union of the original admissible vectors and the vectors passing this test at width max(1,floor(s/16)). Both tests enforce the identical true high-quotient condition. Apply one common low-residue shift to the whole union. Thus the baseline within-row proof applies. The supports stay inside their original intervals, so the geometric cross-row proof also applies.

## Added reciprocal mass

Orient the coordinates as in the baseline's two directed-moment verifiers. For each signed leading digit z, let O_z and F_z be the counts of lower-coordinate vectors passing the old and finer tests. The union adds at least max(0,F_z−O_z) vectors at that leading digit. Both counts come from the coefficients of the (d−1)st power of the lower-coordinate histogram of floor(zᵢ²/s). The largest possible denominator at z is

    U_z = L+(m−z)b^(d−1)+2m(b^(d−1)−1)/(b−1).

A uniform shift of the cyclic alphabet S retains each vector with probability |S|/M. Hence the new part increases the mean harmonic mass by at least the sum over z of max(0,F_z−O_z)|S|/(M U_z). All displayed arithmetic floors are taken down. A shift maximizing the entire enlarged row realizes at least its mean. Separate rows may choose independent shifts.

For a shift restricted to t modulo three, a vector of radius r modulo three is retained with probability 3n_{r−t}|S'|/M. Here n_j counts first-alphabet digits in residue j, and |S'| is the product of the other alphabet sizes. The checker bounds the signed change to the original row by using the least favorable allowed denominator at each exact leading digit. For the first 32 rows, the verifier also counts both masks separately in each pair (leading digit z, lower-coordinate radius modulo three). The positive part of their count difference gives a disjoint lower bound for each such class. Multiply by its conditional inclusion probability and divide by U_z. Add this gain to the certified signed change in the old row for the same residue t. Uniform and conditioned expectations are choices for the same maximizing row. The checker uses the largest available lower bound in each row.

## Product tail and comparison

The zero fiber contains the enlarged head and rows. Nonzero fibers use the last enlarged row alone, retranslated to a common interval, with a shift maximizing cardinality. Its union contains at least Σ_z max(O_z,F_z) vectors before the cyclic filter. Averaging over shifts yields a cardinality floor after that filter. Each nonzero fiber can independently choose between this set and its reflection. The 128-digit outer index construction and its exclusion of mixed progressions are detailed in [Compact_tail.md](Compact_tail.md).

The final lower estimate adds the smaller published directed-moment inner endpoint, the certified row increments and the conservative outer estimate. Both the endpoint and Jensen tail sums are recorded. The final decimal is strictly below the resulting exact rational lower estimate.
