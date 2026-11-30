# Which critical six-term coloring has the largest Fourier peak?

For a sign word c of length N, let L(c) be the largest value, over all real frequencies θ, of |Σ c(n) exp(2πinθ)|/N. Among all 3,552 two-colorings of [1,1131] without a monochromatic six-term arithmetic progression, the maximum is **0.1042314129 to ten decimal places**. Up to reversing the word and exchanging the two colors, exactly one coloring attains it. The directed rational bounds are in result.json. This calculation concerns k=6 only.

## The classified colorings

Kouril and Paul determined the extremal colorings. Up to flipping all signs, each word has a fixed 112-site block alternating with its complement, separated by 11 signs at the positions 113j for 0≤j≤10, indexing the original interval from zero. Their 56-site seed is copied into the checker, which reconstructs and matches every entry of their block. Away from the 11 positions, the sign is (−1)^n χ(n), where χ is the quadratic character modulo 113. Of 2,048 assignments to the eleven positions, precisely 1,776 avoid a monochromatic six-term progression among those positions. The classification gives sufficiency. The checker also tests the complete winning words directly for all six-term progressions. [Kouril and Paul, section 10 and figure 9](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/1132.pdf)

Encode the eleven signs by a nonnegative integer, with bit j set when the sign at 113j is +1. The only possible maximizing masks with the fixed block are **683** and **1706**. They are reversals. The fixed part is also invariant under reversing the 1131 positions because χ(−1)=1. These two masks and their global color exchanges therefore give precisely four maximizing colorings.

## Covering every frequency and every coloring

Multiplying the word by (−1)^n moves its Fourier argument by a half turn and turns the fixed part into ten complete periods of χ. Center the transform at position 565, which preserves its absolute value. At a frequency θ the fixed part, after centering, is the product of the following two real sums, as follows by pairing indices across each midpoint.

    2 Σ_{a=1}^{56} χ(a) cos(π(2a−113)θ)
    2 Σ_{r=0}^{4} cos(π·113(2r−9)θ)

The transform of the other eleven positions has magnitude at most eleven. The checker first samples the half-period grid j/D for D=524288. The other half has the same magnitudes by complex conjugation. If the computed normalized-to-unit-scale bulk magnitude plus eleven is less than 114 before division by N, the program discards the point, with the rounding allowance proved below. At every other point it evaluates all legal masks. A Gray-code ordering changes one sign between successive assignments.

To control the space between sample points, fix a global maximizer of the modulus of a centered transform and rotate the transform by a constant unit complex number to make its value at that frequency real and positive. The real part has derivative zero there and second derivative of absolute value at most 4π² Σ(n−565)². Taylor's inequality bounds its drop to the nearest grid point by

    Δ(D) = π² Σ_{n=0}^{1130} (n−565)² / (2D²).

The maximum modulus is therefore at most the largest sampled magnitude plus Δ(D), in unnormalized units. More strongly, the nearest sampled value for any possible globally maximizing word must lie within Δ(D) of the sampled maximum, allowing for the arithmetic error. The checker uses the conservative margin 0.0023. It keeps three possible coarse cell centers (222758, 222759, 222760) and the two glue masks reported above.

Within these cells it samples an additional grid with spacing 1/(1024D), extending by one fine-grid step on both sides so the nearest fine point is included. It applies the same second-derivative bound with 1024D in place of D. All coarse and fine comparisons have directed error allowances. The result bounds the supremum over the whole frequency circle, including a possible maximizing frequency between fine-grid points.

## Arithmetic enclosures

Machin's identity and 24 terms of each alternating arctangent expansion enclose π rationally. Alternating sine and cosine Taylor polynomials then enclose the elementary grid rotation. Both approximate components are lower endpoints in units of 10⁻²⁰, within two units of the true components. The computed rotation has norm at most one. Each complex rotation and rounding step increases the root-of-unity error by at most five units. Thus all tabulated coarse roots have an error bounded by 5·(2D)·10⁻²⁰. The code applies the product rule for absolute errors to the two factors above, and accounts for both components of each added sign.

On the fine grid the rotation is factored into its coarse rotation and its displacement from the coarse center. The code bounds the displacement table by the same five-units-per-step argument and propagates the errors through the product and all 1131 terms. Integer square roots enclose every reported magnitude. Run python3 check_six.py to reproduce the receipt.
