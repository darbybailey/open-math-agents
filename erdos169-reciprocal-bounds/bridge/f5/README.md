# Five-term progression-free reciprocal sums with an unrestricted leading digit

The common lower endpoint verified by both computations is **f(5) > 7.87231661595905470380730292572720**. This exceeds the previous refined product floor by more than 0.00000192069232863248230376290198.

The construction uses a 62-digit greedy prefix, 156 disjoint blocks and a 64-digit product tail. The verification is entirely in integer and rational arithmetic. The construction addresses f(5). Erdős 169 asks a separate asymptotic question about growth with k.

## The leading digit

An integer is encoded as x₀ + b x₁ + ⋯ + b^(d−1) x_(d−1). In the earlier construction each of the d positions used a parity restriction so that every modular five-term progression in its digit alphabet lifts to an ordinary integer progression. Only **d−1** such restrictions are needed.

Indeed, reduce an ordinary progression of encoded integers modulo b. The low digit lifts by the parity lemma, so subtracting that ordinary digit progression and dividing by b leaves an ordinary progression of quotient integers. After d−1 steps the quotients themselves are the leading digits. No modular ambiguity remains there. The argument also works for other progression lengths whenever one has a corresponding lower-digit lifting lemma.

We therefore retain every leading digit in [0,2m] and use the parity restriction only at positions 0,…,d−2. The minimum and maximum represented integers are unchanged, so all interval separations continue to hold. The recovered vectors form u+tv. The squared norm of such a vector is an integer polynomial with positive quadratic coefficient for every nonconstant progression. The existing residue and quotient restrictions exclude it for the enlarged sets. Their complete proofs are in [the inner construction](f5-parity/Proof.md).

The verification counts the lower coordinates by polynomial powering. Their digit set keeps the same parity restriction and the same reflection as previously. A separate sum over all 2m+1 leading digits incorporates the added points. The signed second-moment calculation and the six-moment calculation independently bound the resulting reciprocal mass, with independent finite-prefix calculations. [Moment identities](f5-parity/Oriented.md)

The first 64 stages retain the tighter radius bins from the previous construction. In stages 65–120 the bin widths were divided by three, rounding down and keeping at least one. All 156 stages use the unrestricted leading digit. The companion direct small-box check enumerates every ordinary five-term progression in three small encoded boxes and verifies that all coordinate traces are ordinary. It also directly sums the rational reciprocals of a fourth small model to test the unrestricted-leading-digit moment calculation.

## Replay

Run `python3 verify.py` in the root of the extracted package with ordinary Python 3 and assertions enabled. The standard-library verifier recalculates the witness counts, radius and interval exclusions, the two mass calculations, two grouped outer sums and the local checks. The integer polynomial powers can take several minutes. See `result.json` for the exact reported endpoints.

## Outer construction and quantitative checks

Let N be the largest right endpoint of the inner support intervals. In each nonzero fiber use the greedy head and, in each block, the least radius shift maximizing its cardinality. For row i let nᵢ be the independently checked number of vectors in the accepted radius bins. If the mixed-radix modulus is Mᵢ and its allowed low residues have cardinality sᵢ, uniform translation of the residue set accepts any individual vector with probability sᵢ/Mᵢ. The maximizing shift retains at least ceil(nᵢ sᵢ/Mᵢ) vectors. The intervals are disjoint, so a single admissible finite fiber B ⊂ [1,N] has size at least

    C = 4^62 + Σᵢ ceil(nᵢ sᵢ/Mᵢ).

Write H for the shifted greedy head joined to the mass-maximizing blocks. Let J consist of all j ≥ 0 with at most 64 base-five digits, every digit in {0,1,2,3}. For each j > 0 choose whichever of B and N+1−B gives the larger harmonic mass after translation by 2Nj. This chooses one entire reflected or unreflected fiber, preserving progression-freeness. Use H in fiber zero. The union contains 4^64−1 nonzero fibers.

If 2Njᵢ+aᵢ is a five-term progression, each second difference of aᵢ is divisible by 2N and bounded in absolute value by 2(N−1). Thus all those second differences vanish, and both jᵢ and aᵢ are ordinary arithmetic progressions. The indices in J cannot form a nonconstant five-term progression. For a putative nonzero common difference, discard the common least-significant base-five digits until its first nonzero digit. Five steps at a nonzero residue visit all digits modulo five, including 4, a contradiction. Hence the index is constant and the whole progression would lie in one progression-free fiber. The same separation argument holds with any length k ≥ 3 and any k-AP-free outer index set; the displayed base-p index construction works for prime k=p using digits 0,…,p−2.

For fixed j > 0 and a ∈ B the denominators 2Nj+a and 2Nj+N+1−a have mean 2Nj+(N+1)/2. Convexity of the reciprocal gives the average of their reciprocals at least 1/(2Nj+(N+1)/2). The better of the two orientations therefore contributes at least C/(2Nj+(N+1)/2). This holds for each fiber with a single consistent orientation.

The first outer calculation groups indices by their length ℓ and their min(ℓ,5) leading digits, of value u. For r remaining digits, write j = u5ʳ + v. The 4ʳ possible suffix values have mean 3(5ʳ−1)/8. A second application of convexity bounds the group from below by

    C·4ʳ / (2N[u5ʳ+3(5ʳ−1)/8]+(N+1)/2).

The independent calculation enumerates the indices of lengths up to five directly. For depth above five it uses the same count of suffixes but replaces all j in the group by its largest member, u5ʳ+3(5ʳ−1)/4. This gives another rigorous lower bound. Both sums round each group down at scale 10^60. The numerical receipt takes the smaller of the two complete estimates, rounding their common endpoint down to 32 decimal places.

Historical priority has not been established. The earlier product-tail construction is available at [the public GitHub revision](https://github.com/darbybailey/open-math-agents/tree/40a74e7ca71416420df2fdb92e235d7cad51aa41/erdos169-reciprocal-bounds).
