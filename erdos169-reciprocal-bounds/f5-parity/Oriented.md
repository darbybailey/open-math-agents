# Directed harmonic averages of the admissible radius blocks

The output certifies a lower bound for the maximum reciprocal mass in each block. Substantially cheaper integers in the occupied boxes come from orienting the digit alphabets towards the origin. All constants in the two replay programs are integers. The construction is finite and permits independent choices of a radius shift in the different blocks.

Fix the stage base B, half-width m, dimension d, and block start L supplied in the witness. For the parity alphabet D of centered digits, every negative digit has its positive mate. The allowed sign law given an absolute value is either symmetric or concentrated on the positive sign. Use the reflected encoding

    L + ∑ᵢ (m−zᵢ) Bⁱ,          zᵢ in D.

Coordinate reflection takes affine progressions back to affine progressions. The squared norm, norm band, and absence of forbidden digit and quotient sequences are unchanged. In fact this simultaneous downward orientation maximizes reciprocal mass among all coordinate reflections for each individual radius shift. Conditional on all coordinate magnitudes, the signs are independent. Each coordinate's reflected value is stochastically no larger than its unreflected value, and the reciprocal is decreasing.

Every admissible vector in the band satisfies the cyclic digit test for the same fraction |S|/M of shifts. The maximum over the shifts is therefore at least the average, obtained by summing reciprocal weights over the full band and multiplying by |S|/M. This defines a single stage set via the least maximizer of harmonic mass. A shift maximizing cardinality can differ from that maximizer.

Let n=d−1, z be the signed leading digit, and x=2L+w−2zBⁿ, with w the block's integer width. Write T=∑_{i<n} 2Bⁱ zᵢ. Twice the reciprocal of the doubled location is 2/(x−T). All permitted residual vectors have |T|<x. The mask condition after fixing the leading digit depends only on the sum of the remaining quantized squared radii. Thus it is symmetric in the lower axes and depends on their signs only through the original alphabet.

Given the lower-coordinate magnitudes, each centered digit has nonnegative moments of every integer order. Moreover, replacing the biased signs by independent fair signs can only decrease the even moments of T. This follows term by term from the multinomial formula: terms with one or more odd exponents have zero fair-sign expectation and nonnegative biased expectation. Hence the full average of 2/(x−T) is at least twice

    N/x + true_M1/x² + symmetric_M2/x³
        + symmetric_M4/x⁵ + symmetric_M6/x⁷.

Here N is the number of admissible lower vectors and each M is a nonnormalized sum over them (and signs). The infinite expansion converges absolutely since |T|<x; omitted averaged terms are nonnegative.

For the radial histogram, let P_r(t)=∑_{z∈D} zʳ t^floor(z²/step). Retain the coefficients at indices compatible with the leading digit. With wᵢ=2Bⁱ and sⱼ=∑wᵢʲ, the first signed moment is s₁ P₁ P₀^(n−1). The symmetric moments at orders two, four and six are the coefficient sums of

    s₂ P₂ P₀^(n−1),
    s₄ P₄ P₀^(n−1) + 3(s₂²−s₄) P₂² P₀^(n−2),
    s₆ P₆ P₀^(n−1) + 15(s₂s₄−s₆) P₄P₂ P₀^(n−2)
      + 15(s₂³−3s₂s₄+2s₆) P₂³ P₀^(n−3).

radial_mass.py uses exactly these identities and includes a brute-force control with asymmetric digits. oriented_six.py checks every supplied start via direct feasibility inequalities for a five-term AP meeting its possible old and new subintervals. The scaled lower endpoints are rounded down separately. The programs require standard Python with assertions enabled.

A separate implementation in check_second.py bounds the same directed harmonic average using the exact signed second moment. Its polynomial is s₂ P₂ P₀^(n−1) + (s₁²−s₂)P₁²P₀^(n−2). Keeping terms of degrees 0,1,2 is valid by their nonnegativity after averaging. The cross-products in this bound are absent from the six-moment lower calculation. Taking the smaller of the two certified totals, or displaying a lower decimal reached by both, gives a result substantiated by both computations.

Run `python3 oriented_replay.py` in the directory containing the frozen 156-stage witness and its original verification files. This recalculates both directed bounds and independently computes the finite base-five prefix and an upper enclosure for the full greedy comparator. The smaller certified endpoint is reported as the common lower bound. The standalone moment checkers can also be run on other stage data.
