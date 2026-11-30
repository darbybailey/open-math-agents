# Reciprocal sums of five-term-progression-free sets: refined blocks and a product tail

The finite set constructed here contains no nonconstant arithmetic progression of five terms. Two exact implementations bound its reciprocal sum from below. Their common lower floor is **f(5) > 7.87231469526672607132499916282522**. This exceeds the previous displayed product-tail floor by more than 0.00000015576619113188769557505479. Machine-readable endpoints are in `result.json`. The construction advances the fixed-length problem f(5). The asymptotic question in Erdős 169 remains open.

## Replay

Extract the package. Run `python3 verify.py` from this directory with ordinary Python 3 and assertions enabled. All dependencies are in the Python standard library. The driver independently rechecks the low-radius alphabets, quotient obstructions, mixed-block gaps, finite greedy head, two harmonic lower bounds, two tail sums and the saved receipt. The large integer polynomial powers can take several minutes. The witness and the local certificates may also be inspected directly in `f5-parity/`.

The previous eight-digit product and its construction are available at the [fixed GitHub revision](https://github.com/darbybailey/open-math-agents/tree/40a74e7ca71416420df2fdb92e235d7cad51aa41/erdos169-reciprocal-bounds). The geometric background appears in [Walker’s paper](https://arxiv.org/html/2203.06045v2).

## Refinement of the inner set

The inner construction uses the 62-digit greedy head and the same 156 block locations, coordinate alphabets, low-radius alphabets and allowed quotient sets as the earlier witness. For a block with d centered coordinates, bin width t, and squared norm R = Σ zᵢ², write b = Σ floor(zᵢ²/t). Then

    tb ≤ R ≤ tb + d(t−1).

Only histogram cells whose entire enclosed range satisfies the recorded quotient restriction contribute to the count and mass. The restriction itself acts on the exact squared norm. A smaller t reduces the uncertainty in R, allowing additional vectors to contribute. For the first 64 blocks the proposed new width is max(1, floor(old width/4)); the refined width is used when its certified coarse reciprocal bound is larger. All widths actually chosen are listed in the witness. A vector progression has a quadratic sequence of squared norms. The forbidden quadratic quotient patterns and modular radius obstructions rule it out under either choice of bin width. The earlier block-joining proof applies to the refined subsets because their interval supports are unchanged.

The zero-index fiber uses all reflected digit orientations and the least radius shift maximizing the harmonic sum in each block. This is a finite specification. Averaging over shifts gives the rigorously computed bounds; it does not require listing a maximizing shift. The two mass calculations use the same witness and independently evaluate its harmonic lower bound. One uses a first signed moment and symmetric even moments through order six. The second uses the full signed second moment. Their independent base-five prefix calculations use different moment expansions and truncation orders. The details are in [the inner proof](f5-parity/Proof.md) and [the moment identities](f5-parity/Oriented.md).

## Outer construction and quantitative checks

Let N be the largest right endpoint of the inner support intervals. In each nonzero fiber use the greedy head and, in each block, the least radius shift maximizing its cardinality. For row i let nᵢ be the independently checked number of vectors in the accepted radius bins. If the mixed-radix modulus is Mᵢ and its allowed low residues have cardinality sᵢ, uniform translation of the residue set accepts any individual vector with probability sᵢ/Mᵢ. The maximizing shift retains at least ceil(nᵢ sᵢ/Mᵢ) vectors. The intervals are disjoint, so a single admissible finite fiber B ⊂ [1,N] has size at least

    C = 4^62 + Σᵢ ceil(nᵢ sᵢ/Mᵢ).

Write H for the shifted greedy head joined to the mass-maximizing blocks. Let J consist of all j ≥ 0 with at most 64 base-five digits, every digit in {0,1,2,3}. For each j > 0 choose whichever of B and N+1−B gives the larger harmonic mass after translation by 2Nj. This chooses one entire reflected or unreflected fiber, preserving progression-freeness. Use H in fiber zero. The union contains 4^64−1 nonzero fibers.

If 2Njᵢ+aᵢ is a five-term progression, each second difference of aᵢ is divisible by 2N and bounded in absolute value by 2(N−1). Thus all those second differences vanish, and both jᵢ and aᵢ are ordinary arithmetic progressions. The indices in J cannot form a nonconstant five-term progression. For a putative nonzero common difference, discard the common least-significant base-five digits until its first nonzero digit. Five steps at a nonzero residue visit all digits modulo five, including 4, a contradiction. Hence the index is constant and the whole progression would lie in one progression-free fiber. The same separation argument holds with any length k ≥ 3 and any k-AP-free outer index set; the displayed base-p index construction works for prime k=p using digits 0,…,p−2.

For fixed j > 0 and a ∈ B the denominators 2Nj+a and 2Nj+N+1−a have mean 2Nj+(N+1)/2. Convexity of the reciprocal gives the average of their reciprocals at least 1/(2Nj+(N+1)/2). The better of the two orientations therefore contributes at least C/(2Nj+(N+1)/2). This holds for each fiber with a single consistent orientation.

The first outer calculation groups indices by their length ℓ and their min(ℓ,5) leading digits, of value u. For r remaining digits, write j = u5ʳ + v. The 4ʳ possible suffix values have mean 3(5ʳ−1)/8. A second application of convexity bounds the group from below by

    C·4ʳ / (2N[u5ʳ+3(5ʳ−1)/8]+(N+1)/2).

The independent calculation enumerates the indices of lengths up to five directly. For depth above five it uses the same count of suffixes but replaces all j in the group by its largest member, u5ʳ+3(5ʳ−1)/4. This gives another rigorous lower bound. Both sums round each group down at scale 10^60. The numerical receipt takes the smaller of the two complete estimates, rounding their common endpoint down to 32 decimal places.

The first 64 block intervals have been independently rechecked with their supplied bin widths. The proof concerns a finite explicit construction. Historical priority has not been established.
