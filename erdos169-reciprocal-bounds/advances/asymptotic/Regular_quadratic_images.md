# Gaps between regular values of a quadratic and a degree-two digit sieve

This manuscript uses two published estimates and elementary arithmetic to increase the density of the digit alphabet available in the reciprocal-sum construction. Write [b]={0,…,b−1}. Fix 0<s<1/3. Uniformly for large k and all primes b>k⁴ there is U⊂[b] of relative density at least 1−O_s(k^(−s)) such that the least representatives of any length-k modular quadratic in U form an ordinary quadratic sequence. Constant and linear sequences are included. The parameter is fixed before k grows.

## 1. A uniform gap bound

Let f(n)=u n+v n², gcd(u,v,q)=1, q>1. For each odd prime p|q require f′(n) to be a unit modulo p. At the dyadic prime, if 4|q choose an r with v₂(f′(r))≤1; if 2∥q one may prescribe either admissible input parity r. For 4|q we may also restrict the input to the parity of the chosen r. For any ε>0 every interval of C_ε q^(1/4+ε) consecutive integers contains y≡f(n) modulo q for some input obeying all these requirements. A translate of the image satisfies the same bound.

For odd p|q with p|v, u is a unit; every output lifts to every power of p with unit derivative. For odd p∤v it suffices that u²+4vy be a nonzero square modulo p. A simple root then lifts to every p-power dividing q. For 2^e∥q, e≥2, restrict y to f(r) mod 8. This suffices even if e≤3. For e≥3 start with n=r mod 8 at modulus 8. At the lift from modulus 2^j, j≥3, replace n if necessary by n+2^(j−t), where t=v₂(f′(r))≤1. This changes exactly the next bit of f(n) and preserves n mod 4 and the valuation t. Here the quadratic remainder is divisible by 2^(j+1). If e=1 one prescribes y≡f(r) mod 2, choosing n≡r mod 2. All local choices combine by the Chinese remainder theorem. For odd q no dyadic condition is needed. In counting y one may in every case use a progression y=y₀+8z with a suitably chosen class y₀.

Let D be the product of the odd primes dividing q but not v. Write L(z)=u²+4v(y₀+8z), whose linear coefficient is a unit modulo D. The number of suitable z in an interval of length H is

    2^(−ω(D)) ∑_{d|D} ∑_z χ_d(L(z)) · 1_{gcd(L(z),D/d)=1},

where χ_d is the product of Legendre symbols at the primes dividing d. In this displayed expansion the nonvanishing condition at primes of D/d is necessary. At primes of d the character already vanishes on zero. The term d=1 is H·φ(D)/D + O(2^ω(D)) inside the common factor. For d>1 expand the coprimality condition by Möbius inversion over e|D/d. For each e the congruence L(z)=0 mod e gives a single class. On that class χ_d(L(z)) is a constant of absolute value one times a shifted primitive character modulo the squarefree odd d, since the new slope is a unit modulo d. For fixed integer R≥2 the Burgess inequality bounds the sum over each such class by

    O_{R,δ}((1+H)^(1−1/R) q^((R+1)/(4R²)+δ)).

If its length exceeds the conductor, remove complete periods first. Empty classes contribute zero. Summing over e,d costs only q^o(1). For H≥q^(1/4+ε) choose R>max(2,1/(2ε)) and then δ sufficiently small. The total error before the common factor is O(H q^(−c_ε)) for some c_ε>0 since R>1/(4ε). The main term there is H q^(−o(1)), so a suitable value exists. A factor eight from the fixed residue class and finitely many small q are absorbed in C_ε. This proves the uniform gap bound, including linear polynomials and q with large prime-power factors.

## 2. A rational period for a trace missing an interval

Set λ=k^(−s). Delete the top interval [1−λ,1) of the unit circle, interpreted in [b] by division by b. A surviving quadratic P(n)=A₀+A₁n+A₂n² modulo b, 0≤n<k, misses that interval. The finite Fourier polynomial in section 1 of the companion *Quadratic_unwrapping.md* gives 1≤h≪λ⁻¹ with |∑e(hP(n)/b)|≫λk. Here e(t)=exp(2πit). Use Brandes–Chen–Shparlinski, Lemma 7.1 (Baker's simultaneous approximation), for this sum, shifting its index by one if needed. Its amplitude exceeds k^(1/2+ε₀) for some fixed ε₀>0. There are integers q,u,v with gcd(q,u,v)=1 such that

    q ≤ λ^(−3) k^o(1),    E_i=q A_i−b a_i,
    |E_i|/b ≤ λ^(−2) k^(−i+o(1)),     a₁=u, a₂=v.

Indeed if q′ is the lemma's common denominator for the coefficients of hP/b, use hq′ for the coefficients of P/b; multiplication of the coefficient errors by q′ cancels the q′⁻¹ in Lemma 7.1. Reduce the common gcd. The first-to-last discrepancy in the residual phase (E₁n+E₂n²)/(qb) over any run of at most 2q steps inside the original interval is O(λ⁻² k^(−1+o(1)))=o(λ). Also q=o(k). These assertions both use s<1/3. If q=1 the representatives of consecutive terms differ by the actual ordinary polynomial increment E₁+(2n+1)E₂: the end seam rules out wrap. The surviving trace then unwraps.

For q>1, over the first q indices the actual phases lie within o(λ) of a translate of the complete rational orbit f(n)/q. Consequently that rational orbit misses an interval of length at least λ/2. By section 1 its maximum gap in a unit circle is at most O_ε(q^(−3/4+ε)). It follows that q ≤ Q=C_ε λ^(−1/(3/4−ε)). Constants can be enlarged to cover small q.

## 3. Local deletion eliminates all q>1

Use dyadic ranges S≤q<2S up to Q. Reserve one of the longest contiguous index intervals on which E₁n+E₂n² is monotone, of length at least (k−1)/2. Read it from its larger end to make the residual phase nonincreasing. Among its first q indices, the regular-value gap bound selects a seed whose true representative divided by b lies between 0 and w=min(1,C_ε(λ+S^(−3/4+ε))). More precisely, select a rational phase at least λ/4 above zero within O_ε(S^(−3/4+ε)) of λ/4, and use the o(λ) perturbation; when the width is 1, any regular seed suffices. Its index n₀ runs over every residue class modulo q, independent of the direction of traversal.

We need one prime p|q and v_p(E₁+2n₀ E₂) bounded. If q has an odd divisor take any odd p|q. Modulo p this derivative is −b times the regular derivative in section 1. If q is a power of two and 4|q, select r with v₂(u+2rv)≤1 (when u is even, v is odd and one of r=0,1 works); the output used by section 1 has a preimage with that parity. As q is divisible by 4, the valuation of the error derivative there equals the chosen 0 or 1. If q=2 choose directly the parity r with v₂(E₁+2rE₂)≤1; if E₁ is even then E₂ must be odd, by primitivity and odd b. Section 1 allows this parity to be imposed. The optional constraint for 4|q can be applied at every even q. The rational numerator need not determine a unique input. One chooses the regular preimage first; a run of q consecutive indices realizes it.

Take K=⌊k/(16S)⌋, decreasing it by one if needed for small k. For large k this is positive uniformly in the selected ranges. Use the K times starting at n₀ and moving by ±2q in the chosen direction. They fit in the monotone interval as q=o(k). The rational part has constant phase there. Each residual increment has magnitude o(λ) and has nonpositive sign. A downward wrap would land in the deleted end interval. Thus all representatives of this subsequence are ordinary integers in [0,wb], given by a quadratic F(j)=z₀+Uj+Vj² where U=±2(E₁+2n₀E₂) and V=4qE₂. For odd p we have v_p(U)=0 and v_p(V)>0. For p=2, v₂(U)≤2 and v₂(V)≥3 (or V=0). Consequently v_p(F(j)−F(l))=v_p(j−l)+v_p(U). The K values are distinct modulo the smallest p-power m≥4K. Here m≤4pK=O(k).

For every prime p≤2S choose a set of residues modulo m that meets every K-term quadratic trace with integer coefficients having K distinct residues. At most m³ traces need to be hit, so independent uniform sampling gives a hitting set of density O(log(2k)/K); a fixed translate remains a hitting set. In the integer range [0,wb] delete a suitable translate of these residues, costing relative to [b] at most O((w+1/b) log(2k)/K), by averaging. Repeat for each S and p. The protected width w depends only on S,k. This kills the subsequence above. The relative cost over all dyadic ranges is at most

    O_ε((log k)/k · ((λ+1/b) Q² + Q^(5/4+ε))).

As ε tends to zero the exponent of 1/λ in the parenthesis tends to 5/3. For each fixed s<1/3 choose ε small enough to make this cost o(λ). Adding the initial seam costs O(λ); the prime b>k⁴ prevents any rounding problem. Thus every surviving modular trace unwraps. The proof uses existence of finite hitting sets and is uniform in b.

## A shorter route to an exponent above two

A special case avoids the localization to a short initial arc in section 3. Set s=1/4, ε=1/100 in sections 1 and 2. With Q≪λ^(−50/37), simply delete the p-power hitting masks over all representatives and all p≤2S for every dyadic range S≤Q. The same p-regular subsequence exists by taking a suitable n₀ among the first q indices and moving forward. One can also take n₀=0 or 1 after selecting a prime divisor, choosing a regular error derivative there. Two successive increments have size o(λb); the end seam prohibits wrapping in either direction, irrespective of the sign. Hence K distinct residues are covered exactly as above. The cost is O(Q² log(k)/k)=o(λ) because (1+100/37)/4 < 1. This proves the needed quadratic digit estimate with r=1/4 without using a localized deletion.

The three-band equation at r=1/4 gives a=(√13−1)/4. One application of the higher-degree digit lemma at degree four with exponent 1/9 (strictly below 1/8) gives a harmonic exponent

    1 + a + 1/4 + 1/9 = 1 + √13/4 + 1/9 > 2.01.

The last inequality follows already from (3236/900)² < 13, since (3236/900)/4 + 1/9 = 1.01. The higher-degree construction and the linear induction are still part of this shorter deduction.

## Consequence

In the three-band recurrence of the companion research note one can use any fixed r<1/3 for the quadratic digit exponent in place of 1/7. Write a for the positive solution of a²+(1−2r)a−(1−r)=0. Then f(k)≫_r k^(1+a+r). As r increases to 1/3, a tends to 2/3 and the harmonic exponent tends to 2. The additional degree-four step in the companion *Power_198.md* applies a higher-degree mask once more. None of these absolute powers determines the unrestricted growth relative to log W₂(k).

### References

- Julia Brandes, Changhao Chen and Igor E. Shparlinski, “Local mean value estimates for Weyl sums,” *Revista Matemática Iberoamericana* 40 (2024), 2095–2134, Lemma 7.1. https://doi.org/10.4171/RMI/1495
- For the primitive cubefree-modulus inequality used in section 1 see Burgess, “On character sums and L-series. II,” *Proc. London Math. Soc.* 13 (1963), 524–536, and the introduction to *Explicit Burgess inequalities for cubefree moduli*. https://personal.math.ubc.ca/~gerg/papers/downloads/EBICM.pdf
