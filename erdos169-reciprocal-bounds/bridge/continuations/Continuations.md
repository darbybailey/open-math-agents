# A uniform estimate for the harmonic mass beyond any prescribed prefix

Let k≥3, N≥1 and P⊆[1,N] be any set with no nonconstant k-term arithmetic progression. For n≥1 let rₖ(n) be the largest cardinality of such a subset of [1,n]. Define

    Jₖ(N) = Σ_{j>N} rₖ(j)/[j(j+1)].

Let Vₖ(P,N) be the supremum of the reciprocal mass beyond N of all progression-free continuations that agree with P through N. For all N and P,

    (4/15) Jₖ(N) ≤ Vₖ(P,N) ≤ Jₖ(N).

For k≥6 and any prime k/2 < p ≤ k there is the additional lower factor

    βₖ = [(p−1)/(p+1)] [1−4/(k−1)].

In particular the relative error of using Jₖ(N) for the continuation is O(1/k), uniformly in the cutoff and the chosen prefix. The assertions apply to extended nonnegative reals; lower bounds are obtained already by suprema of finite constructions.

### Upper bound

For every continuation A, writing 1/a as the telescoping sum of 1/[j(j+1)] over j≥a gives

    Σ_{a∈A, a>N} 1/a = Σ_{j>N} |A ∩ (N,j]|/[j(j+1)] ≤ Jₖ(N).

### A construction for every k

For each M=3ʰN, h≥0, put a translate of a cardinality extremizer of [1,M], or its reflection, in [2M,3M−1]. All earlier selected points are at most M. A crossing progression would have step at least M. At least two consecutive terms would be on the same side, of span at most M−1, which excludes that step. This argument applied at the last occupied block proves the entire union is admissible.

A point and its reflected image in the new block have sum 5M−1. By convexity the better orientation contributes at least 2rₖ(M)/(5M−1). Meanwhile partitioning [1,j] into intervals of length at most M gives rₖ(j)≤2rₖ(M) for M<j≤2M and ≤3rₖ(M) for 2M<j≤3M. The respective sums of 1/[j(j+1)] are at most 1/(2M) and 1/(6M). Thus that block weighs at least 4/15 of the part of Jₖ(N) corresponding to M<j≤3M. Sum the bounds over h.

### An estimate tending to equality

For M=2ʰN choose n in [M,2M] maximizing d=rₖ(n)/n over integer n in the interval. Let S⊆[1,n] attain its cardinality. The set

    B = { p(a−1) + t + 1 : a∈S, 0≤t≤p−2 }

lies in [1,pn] and has (p−1)nd elements. A nonzero progression step modulo p would visit the missing residue within k terms, since p≤k. A positive step divisible by p gives a constant low digit and a nonconstant progression in S. Thus B is k-term-progression-free.

In the M-site slot (M,2M], leave the first g=⌊(2M−1)/(k−1)⌋ sites empty. For any progression whose last term is in this slot and whose first term is positive, the step is at most g. Entering its occupied part from an earlier slot would require a step of at least g+1. We can therefore select a translate of B independently in each slot, keeping just the unguarded sites it covers.

There are pn+M−1 overlapping shifts between the full length-pn interval and the M-site slot. Under a uniform choice each individual slot site is covered by B with probability

    (p−1)nd/(pn+M−1) ≥ [(p−1)/(p+1)]d.

The empty guard costs at most g/(M+1) ≤ 2/(k−1) in reciprocal mass, while the full slot weighs at least 1/2. Some translate therefore attains at least βₖ d times the full slot mass. Every j in the slot has rₖ(j)/j ≤ d. Consequently d times the slot mass dominates the corresponding sum in Jₖ(N). Sum over all slots. Bertrand's postulate permits choosing p>k/2, so βₖ→1.

### What this identifies for Erdős 169

Write Fₖ(N) for the finite maximum reciprocal sum through N. In the finite-valued case,

    max(4/15, βₖ) Jₖ(N) ≤ f(k)−Fₖ(N) ≤ Jₖ(N)    (k≥6).

For the lower bound continue an optimal finite prefix. For the upper bound use the best possible prefix and the preceding tail bound. For a different prescribed prefix, its optimal continuation value Vₖ(P,N) still satisfies the same two inequalities. In particular, for k→∞, estimating the mass forgone at *any* computational cutoff amounts, to a uniform relative error tending to zero, to estimating the remaining interval-density sum. The theorem leaves open how large that sum is in units of log W₂(k).

### A tail criterion at the van der Waerden threshold

Put W=W₂(k), the least interval length forcing a monochromatic k-term progression in every two-coloring, and set Mₕ=2ʰW. Then the following three limits are equivalent as k→∞:

1. f(k)/log W → ∞.
2. Jₖ(W)/log W → ∞.
3. [Σ_{h≥0} rₖ(Mₕ)/Mₕ]/log W → ∞.

Indeed the best possible prefix contributes at most the harmonic number H_W≤1+log W. The uniform continuation bounds therefore give the first equivalence. For the second, rₖ(M)≤rₖ(j)≤2rₖ(M) for M<j≤2M, and the sum of 1/[j(j+1)] over this slot is M/[(M+1)(2M+1)]. Its contribution to Jₖ(W) lies between rₖ(M)/(6M) and rₖ(M)/M. Sum over the dyadic slots. The same reasoning works with any prescribed admissible prefix at W, including one chosen from a critical coloring. The unresolved quantity is the accumulated density of progression-free sets across scales beyond W.

This proof adapts Gerver's separated-interval idea and the [project's guarded global comparison](https://github.com/darbybailey/open-math-agents/blob/40a74e7ca71416420df2fdb92e235d7cad51aa41/erdos169-reciprocal-bounds/asymptotic/Guarded.md). The low digit expands an ordinary interval extremizer before the translated crop. This supplies the relative bound on a tail with an arbitrary prescribed prefix, including cutoffs depending on k. This is a manuscript proof. Companion `check_continuations.py` replays small cases, including the possible negative shifts.
