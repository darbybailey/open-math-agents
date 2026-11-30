# A quadratic sieve for Erdős 169

For all sufficiently large integers k there is an absolute c>0 such that f(k)≥c k^β with

    r=1/7,   a=(√193−5)/14,   β=1+a+r=1.7780317135321289….

The elementary core gives the simpler exponent (1+√5)/2+1/7 by using the previous linear-digit lemma unchanged. The final section optimizes the induction itself. All constants are absolute. We write [m]={0,…,m−1}. A polynomial trace is the ordered sequence P(0),…,P(k−1); repetitions are permitted. Ordinary traces are integer-valued polynomials on the integer parameter. Unwrapping means that the least nonnegative representatives of the entire modular trace themselves form such a polynomial of the stated degree. The argument requires no claim of historical priority.

## 1. A missed interval gives a nearby rational quadratic

Write e(x)=exp(2πix). Let b>k⁴ be an odd prime, and put λ=k^(−1/7). Suppose (A+Bn+Cn²)/b modulo one, 0≤n<k, avoids a circular interval of length λ. Then there are integers 1≤q≤C₀ λ^(−3), u,v and errors E₁=qB−bu, E₂=qC−bv such that

    |E₁| ≪ b λ^(−4)/k,   |E₂| ≪ b λ^(−3)/k²,   gcd(q,u,v)=1.

Here C₀ is a fixed absolute constant, unrelated to the leading coefficient C. Every integer-valued quadratic modulo odd b has a representative of this power-basis form, since 2 is invertible.

**Detecting a frequency.** Let D_H(x)=∑_{j=0}^{H−1}e(jx) and K_H=|D_H|⁴/∫|D_H|⁴. Its integral is one. The denominator is ≫H³ by restricting to |x|≤1/(10H). From |D_H(x)|≤min(H,1/(2||x||)) one gets ∫(1−cos(2πx))K_H dx ≪ H^(−2). For H=⌈c₀/λ⌉ with a sufficiently large absolute c₀, consider

    T(x)=(cos(2πx)−cos(πλ))K_H(x).

Its mean is ≫λ², its integral absolute value is O(λ²), and it is nonpositive outside the interval of length λ centered at zero. Translate it to the omitted interval. Each of its O(1/λ) Fourier coefficients has modulus O(λ²), while its empirical average is nonpositive. Thus some 1≤h≪1/λ has |∑_{n<k} e(h(Bn+Cn²)/b)|≫λ k.

**Controlling the quadratic coefficient.** Let θ=2hC/b and X=⌊k² λ³⌋. Dirichlet's pigeonhole principle gives reduced u′/q′ with 1≤q′≤X and |θ−u′/q′|≤1/(q′X). Squaring the exponential sum gives at most k+2∑_{1≤j<k}min(k,1/(2||jθ||)), with exact integers contributing k inside the sum. For every block of ⌊q′/2⌋ consecutive indices, any two jθ in that block have circular distance ≥1/(2q′): the rational points are ≥1/q′ apart and the error of their difference is at most 1/(2q′). Thus the sum per block is O(k+q′log(2q′)). The case q′≤2 already satisfies the claimed denominator bound. For q′>2 division by k² shows

    λ² ≪ 1/q′ + (log k)/k + q′ log(k)/k².

The final term is at most λ³ log k=o(λ²). Hence q′≪λ^(−2). For the linear coefficient, split the original h-exponential sum into classes modulo 2q′. The rational phase u′n²/(2q′) is constant in each. The error phase (θ−u′/q′)n²/2 has total variation O(k²/(q′X)) there, by monotonicity of n² and the Lipschitz bound for e. Partial summation of the remaining geometric progression gives, unless the linear frequency is integral,

    λ k ≪ (q′ + k²/X) / ||2q′ h B/b||.

Since q′≪λ^(−2) and k²/X≪λ^(−3), this bounds the linear error. For integral frequency it is zero. Take denominator 2q′h and integer numerators nearest to its linear and quadratic coefficients. Dividing the three integers by their common gcd preserves or improves all the bounds. This proves the assertion, including the case of affine or constant traces.

## 2. A large quadratic-unwrapping digit alphabet

For each b as above there exists U⊂[b] of relative deficit O(k^(−1/7)) on which every k-term quadratic trace unwraps. Remove the end seam z/b≥1−λ, using at most λ+1/b of all sites. Let Q=⌈C₀ λ^(−3)⌉ and K=⌊k/(4Q)⌋. For each prime p≤Q put m_p equal to the smallest p-power ≥4K. Its size is at most 4Kp=O(k). There are at most m_p³ traces modulo m_p of the form F(j)=a₀+a₁j+a₂j², 0≤j<K. Among traces with K distinct positions, some hitting set has density O(log k/K): sample ⌈4m_p log(2m_p)/K⌉ uniform positions, and union bound the probability any trace is missed. In [b] remove a random translate, modulo m_p, of this hitting set for each p≤Q. The expected fraction removed, by π(Q)≪Q/log(2Q), is O(Q²/k)=O(λ). Choose shifts realizing this bound. Covering every trace is invariant under translation.

Take a surviving trace and the q,u,v,E₁,E₂ from section 1. If q=1, consecutive modular increments are represented by E₁+(2n+1)E₂, of magnitude o(λb). All values lie in the complement of the end seam, so those increments must equal the actual signed differences of representatives. This unwraps the trace. If q>1, choose a prime p|q. At least one of E₁,E₂ is a p-unit since gcd(q,u,v)=1 and b is a prime >Q. If p is odd, choose r₀∈{0,1} such that E₁+2r₀E₂ is a p-unit. If p=2 choose r₀∈{0,1} with v₂(E₁+2r₀E₂)≤1; when E₁ is even and E₂ is odd the two choices differ by 2 modulo 4. Consider n=r₀+2qj for 0≤j<K; these indices lie inside [k]. Its representatives follow the ordinary integer polynomial

    z_(r₀) + U j + V j²,    U=2(E₁+2r₀E₂),    V=4qE₂.

Indeed this expression gives the correct residues, and each of its increments equals 2E₁+4(n+q)E₂, of magnitude o(λb). At every step, the seam rules out wrapping. The valuation v_p(U) is zero for odd p and at most two for p=2, whereas V has strictly greater valuation (including V=0). Hence v_p(F(j)−F(l))=v_p(j−l)+v_p(U) for distinct indices. The K terms are distinct modulo m_p since |j−l|p^v_p(U)<4K≤m_p. This contradicts the hitting set. This establishes U.

## 3. Dense intervals avoiding all quadratic traces

Write L=log(2m). For all k and m, an ordinary subset of [m] avoids every nonconstant integer-valued quadratic trace of length k and has deficit

    O(k^(−r) + √(L/k^(1+r))),    r=1/7.                  (Q)

The bound is trivial if the right side is at least a sufficiently small constant. Otherwise take d=max(1,⌊√(L/k^(1−r))⌋), choose by Bertrand an odd prime b in [B,2B], B=max(k⁴+1,⌈exp(L/d)⌉), and encode [b]^d in base b. Restrict each digit to U, at fraction cost O(d k^(−r)). For a surviving integer-valued quadratic trace, its low digits follow an ordinary quadratic by section 2. Subtract it and divide by b; the quotient trace is again integer-valued quadratic. Repeat. Thus upon a trace the vector digits are integer-valued polynomials x_i(n) of degree ≤2.

Impose one more translated restriction on the integer key R=4∑x_i². Each 2x_i is a polynomial with integer coefficients. For any nonconstant vector trace put t=max_i degree(x_i)≥1. The coefficient of n^(2t) in R is a positive integer, the sum of squares of the corresponding leading coefficients. Those coefficients are O(b) since 2x_i(0),2x_i(1),2x_i(2) determine them, so choose a fixed C₁ with that top coefficient ≤C₁ d b². Fix a prime k/2<p≤k with p>4, and take the least s with p^s>C₁ d b². Some H⊂F_p of size ≤⌈25 log(2p)⌉ meets the value set of every nonconstant polynomial of degree ≤4: each image has ≥p/4 points and there are at most p⁵ polynomials. Exclude p^s-residues having any base-p digit in H. This costs a fraction ≤s |H|/p ≪ (log b+log(2d)+log k)/k of all residues. Averaging a uniform translate in the key R bounds the omitted vector fraction by the same expression. Along any nonconstant trace, choose the minimum p-adic valuation among nonconstant coefficients of R; it is <s by the top coefficient bound. The digit at this valuation in R plus the constant shift is a nonconstant degree ≤4 polynomial modulo p. Among k consecutive times it meets H. Thus the encoded subset is quadratic-trace-free.

The total loss is O(d k^(−r)+L/(dk)+(log k)/k) since d≤1+k^r in the nontrivial case. Optimizing d gives (Q), with d=1 when its unfloored choice is <2. The grid has b^d≥2m points. Its complete length-m blocks cover at least half its points; some complete block has at most twice the global deficit, and translating it preserves the exclusion. All finitely many small k use absolute constants.

For the first consequence choose a fixed small η>0, K_lin the golden proof's linear digit alphabet, and dimension d≈η k^a₀, a₀=(√5−1)/2. Take prime b≈exp(η k^(1+r)). The restriction to K_lin costs O(d k^(−a₀)). The squared radius of the vector digits lies in [0,d b²]. Apply (Q) to an interval of length 2d b²+2: under a shift chosen uniformly from [0,d b²], each key hits its omitted positions with probability at most twice its deficit. One shift retains positive constant density, since η can be chosen small and k is large. Its points avoid every nonzero linear AP, whose radius would give a nonconstant ordinary quadratic with positive leading coefficient. Translating and cropping the resulting interval of length b^d gives f(k)≫log(b^d)≫k^((1+√5)/2+1/7). This already strictly exceeds the previous exponent.

## 4. Three denominator bands improve the linear induction

This section uses the localization and elementary square-radius lemmas of sections A–C of the companion *Golden_bootstrap.md*. We record the changes, including how the absolute constants enter the strong induction. Set

    a=(√193−5)/14,   r=1/7,   β=1+a+r,   s=(1−a)/a.

Then 0<1−a<s<a<1, a+r<1, and s=(a−r)/(1−r). For E≥1 let U₁(t) state that every prime b≥t⁴ admits a linear-unwrapping digit set losing at most Et^(−a) of its points. Choosing a large E will close this premise inductively.

Given U₁(t), there are two uniform upper bounds for the relative deficit of an ordinary t-AP-free subset of [m], with L=log(2m). First, the basic translated square-radius mask, as in section A of the companion proof, gives

    O(E t^(−a) + E^(1/2) L^(1/2) t^(-(1+a)/2)).          (I)

Second, impose the quadratic mask (Q) on the squared radius instead. Digit encoding with d coordinates and prime b≈max(t⁴+1,exp(L/d)) costs dEt^(−a). The other cost is

    O(t^(−r)+sqrt((L/d+log t+log(2d))/t^(1+r))).

Indeed choose the ordinary trace-free interval of length 2d b²+2 from (Q); the uniform shift just used in section 3 at most doubles its deficit. Choose d=max(1,⌊(Lt^(2a−1−r)/E²)^(1/3)⌋). If the final bound is nontrivial, d≤1+t^a/E, so log(2d)=O(log t). Comparing with the unfloored minimizer separately below and above 2 yields

    O(E t^(−a) + t^(−r) + E^(1/3) L^(1/3) t^(−β/3)).     (II)

Both estimates also hold, with new absolute constants, for avoiding length-t modular APs whose difference has additive order ≥t on an arbitrary circle of size m. For clarity, for each bound individually let δ be the displayed sum without its constant. If δ≥1/16 the statement follows by removing the whole circle. If m<t there are no forbidden progressions. Otherwise use R=ceil(1/δ), remove the end seam of relative width 2/R, and remove the complement of an ordinary t-free set from (I) or (II). Dirichlet approximation of the difference as in section B of the companion gives a denominator q≤R. For q=1 the AP unwraps and has been excluded. For q≥2 and dyadic S≤q<2S, a surviving AP contains an ordinary progression of length floor(t/(2S)) in the initial min(m,floor(3m/S)+1) residues. Eliminate the latter there with (I) or (II). The factor in relative cost is O(1/S); a term of the form t^(−v)L^u sums as ∑ S^(v−1), convergent over dyadic S since each of a,r,(1+a)/2,β/3 is <1. R≤1+t^a/E<t/4 for large t, so all floors are bounded by absolute factors. This argument uses U₁ at parameters ≤t. It supplies both cyclic estimates with constants independent of E.

To prove U₁(k) for the next k, remove an outer end seam of cost O(1/Q), Q=⌊k^a⌋. As in section C of the companion, in a dyadic band S≤q<2S a surviving wrapped progression yields a localized ordinary progression of length K=⌊k/(2S)⌋, comprising a step which is a p-unit for some p|q, in the initial O(b/S) positions. The case q=1 unwraps. For S≤k^(1−a) use the existing per-prime argument: all these bands together cost O(k^(−a)). For larger S form P=∏_{p≤2S} m_p with m_p the least p-power ≥K. Its logarithm is O(S) since S>k^(1−a), and a localized step has order at least K in its factor for p|q. The cyclic estimates apply because K<k. Uniform CRT translations applied just on the initial band cost a fraction O(1/S) times the cyclic deficit. Use (I) for S≤k^s and (II) for S>k^s.

Across the two ranges, the total linear-in-E term is O(E k^(−a) (k^(1−a))^(a−1)). In the middle range the other cost, summed over dyadic S, is dominated by its largest scale:

    O(E^(1/2) k^(−(1+a)/2) (k^s)^(a/2)) = O(E^(1/2) k^(−a)).

In the upper range both costs are dominated by their smallest scale, as their powers of S are negative. They are

    O(k^(−r) (k^s)^(r−1)) = O(k^(−a)),
    O(E^(1/3) k^(−β/3) (k^s)^((a+r−1)/3)) = O(E^(1/3) k^(−a)).

The three equalities follow from 7a²+5a−6=0; equivalently a²+(1−2r)a−(1−r)=0. The geometric sums introduce only constants depending on these fixed exponents. Hence total deficit divided by k^(−a) is ≤C₁ E k^(-(1−a)²)+C₂ sqrt(E)+C₃ E^(1/3)+C₄. First choose an absolute k₀ making the linear coefficient ≤1/4. Next choose E≥k₀^a sufficiently large to absorb the other terms. For t<k₀ use the empty alphabet. This closes the strong induction.

In (II), taking m=⌊exp(c₀ k^β)⌋ for small absolute c₀ gives density at least 1/2 for large k. A uniformly random translate in [2−m,m], intersected with [1,m], has expected harmonic sum |A|H_m/(2m−1)≥H_m/4. This proves f(k)≫k^β.

Applying also section E and the guarded-interval comparison in the companion packet gives

    f(k) ≥ (1−O(k^(−a))) log W₂(k) + c k^β .

For this extra claim the proof of U₁(k) works for b near W₂(k)−1 with b≡1 mod ⌊k^a⌋!, as only its coprimality with candidate denominators was needed in the outer linear induction. The prime radices in the quadratic unwrapping and recursive interval steps are unchanged. The critical-color product gives densities at least (1/2−O(k^(−a)))^j up to b^j, and (II) gives density ≥3/4 up to exp(c₀ k^β) for a smaller c₀. Integrate the better density and apply the guarded-interval theorem. The full divergence follows if log W₂(k)=o(k^β). Controlling all possible growth rates of W₂(k) remains open.

## Context

The procedure of successively restricting norms in high-dimensional digit grids belongs to the tradition of Behrend and Rankin, including Rankin's *Sets of integers containing not more than a given number of terms in arithmetical progression* (Proc. Roy. Soc. Edinburgh A, 1961). The proof above makes the dependence on k uniform using the quadratic missing-interval estimate. Background on polynomial equidistribution appears in Green and Tao, *The quantitative behaviour of polynomial orbits on nilmanifolds*, Annals of Mathematics 175 (2012), 465–540, Section 4. The one-dimensional estimates actually used above have been proved explicitly. The historical priority of the exponent has not been established.

## Finite checks

Run `python3 check_quadratic.py` with standard Python. Five complete circle censuses (radices 17, 23, 31, 43, 61) check literal proposed alphabets against all constant, linear and quadratic coefficient triples. The first enumeration uses power-basis coefficients to identify all wrapped supports. A second enumeration uses finite differences to verify every trace surviving in each supplied alphabet. A separate test checks 650 prime-local polynomials, including 54 binary cases with linear coefficient of 2-adic valuation two. The no-wrap identity and power-modulus distinctness are explicitly checked on 1,060 surviving subsequences, 1,029 from genuinely wrapped original traces. The rational grid check compares 7,001 choices of the induction exponent against all three scale inequalities and brackets the analytic optimum between 0.63517 and 0.63518. The finite checks are diagnostics; sections 1–4 prove the asymptotic statement.
