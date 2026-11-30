# The underlying 80-block construction

The geometric and finite-field arguments below apply to every shift and either reflection in a containing interval. The original mass estimate in this note uses a cardinality-maximizing shift. The [original 80-block proof](https://github.com/darbybailey/open-math-agents/tree/8be3c7aee4c8d2ca4f6a26b2488f991016a7c6ec/erdos169-reciprocal-bounds/bridge/f7) chooses a mass-maximizing shift for the zero fiber and cardinality-maximizing shifts elsewhere.

## Digit lifting and the radius test

For fixed row parameters m, d, r let b be the smallest odd integer greater than 3m. For a lower radix digit x in [0,2m], require x to be even whenever x≤2m−(b+1)/2. The top digit may take every integer in [0,2m]. Translate the resulting d-digit integers into one interval, described below.

Any five consecutive representatives in the lower alphabet forming a progression modulo b form an ordinary integer progression. If the forward modular step D uses both ordinary jumps D and D−b, shorten notation by reversing so D>b/2. Both jump magnitudes lie between b−2m and 2m. Two jumps of like sign cannot occur in a row since 2(b−2m)>2m. The two starts of positive jumps in the four alternating jumps then lie in [0,2m−D], where all allowed digits are even. Their difference 2D−b is odd, a contradiction. The overlapping five-term windows of a seven-term progression give the same conclusion for the whole sequence. Successively subtract the ordinary lower digit traces and divide by b. After d−1 divisions the remaining scalar quotients are already the top digit. Thus all coordinate traces of an integer progression are ordinary.

Let zᵢ=xᵢ−m and R=Σ zᵢ². Keep vectors whose R modulo M=7ʳ belongs to a translate of the numbers with r base-seven digits from {0,1,2,3}. For a vector progression u+tv, the radius is A+Bt+Ct², with C=Σvᵢ². A nonconstant polynomial of degree at most two over the field of seven elements cannot have all its values in {0,1,2,3}. The verifier checks every coefficient triple. A second check uses the first three values and their second difference. Apply this fact to the low digit of R minus the shift. Its constancy forces 7 to divide both nonconstant coefficients. Divide after subtracting the fixed digit and repeat, proving M divides C. The finite witness requires dm²<9M. Since [R(0)+R(6)]/2−R(3)=9C and all three radii lie in [0,dm²], C must be zero. The retained block is seven-term-progression-free.

## Mass and joins

Let T be the number of allowed lower digits, as counted in two ways by the checker. Every vector survives the radius test for exactly 4ʳ of its 7ʳ shifts. Some shift therefore retains at least ceil[T^(d−1)(2m+1)4ʳ/7ʳ] vectors. Use the least maximizing shift, then the better of the block and its reflection in its containing interval [L,L+w]. For any point x and its reflection 2L+w−x, convexity gives an average reciprocal of at least 1/(L+w/2). This proves a block lower bound using only its cardinality. Its width w is 2m(1+b+⋯+b^(d−1)).

Suppose all earlier accepted values lie in [1,E]. In a crossing seven-term progression, let t be the number of old terms. Its positive step is at most floor((E−1)/(t−1)) if t≥2, and at most floor(w/(6−t)) if t≤5. Take the minimum of the applicable bounds, maximize this over t=1,…,6, and start the new block one more than E plus this maximum. The jump from the last old term to the first new term is then too large. The verifier independently checks every split by intersecting the pairwise inequalities on the common step. The stage file contains all 80 triples (m,d,r); the rule determines all their positions.

The head consists of n≥1 whose n−1 fits in 100 base-seven digits from {0,1,2,3,4,5}. A nonconstant seven-term progression would take all seven residues at the first digit where its common difference is nonzero modulo seven. Its endpoint is E=1+5(7^100−1)/6.

## Independent numerical checks

For a highest nonzero digit b and a suffix of length l, write n=(b+1)7ˡ−z, where z has l complementary digits from {1,…,6}. The nonnegative geometric expansion of 1/n lets a finite prefix be bounded from below by truncation. One implementation uses raw integer moments of z through order 111. The other uses downward rounded normalized moments of z/7ˡ through order 121. Both count the all-zero word separately. For the full infinite greedy sum, let U_j be the sum over all l of (6/7)ˡ times the jth moment of z/7ˡ. The digit recursion yields U₀=7 and

    (7^(j+1)−6) U_j = Σ_{i<j} binom(j,i) U_i Σ_{a=1}^6 a^(j−i).

The full sum equals 1+Σ_{b=1}^5 Σ_{j≥0} U_j/(b+1)^(j+1). Since 0≤U_j≤7, truncation after order J incurs error at most Σ_{b=1}^5 7/[b(b+1)^(J+1)]. This gives the upper comparator in the receipt. Each finite block contribution is calculated once with downward fixed-point rounding and independently with an exact rational accumulator. Both methods give a strictly larger mass than the full greedy upper endpoint.

The construction uses the Behrend–Rankin norm method and digit restrictions. Context: [Walker, Integer Sets of Large Harmonic Sum Which Avoid Long Arithmetic Progressions](https://arxiv.org/abs/2203.06045) and [Erdős Problem 169](https://www.erdosproblems.com/169). The claim is a fixed-length constructive estimate; the asymptotic divergence remains open.
