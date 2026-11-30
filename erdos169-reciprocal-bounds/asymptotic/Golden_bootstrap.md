# A uniform power bound via localized arithmetic progressions

Write a=(√5−1)/2, β=1+a=(1+√5)/2, and [m]={0,…,m−1}. Progressions have integer parameter values 0 through k−1. A digit set unwraps k-progressions modulo b if the representatives of every such progression in the set form an ordinary affine sequence. Constant progressions are allowed.

**Manuscript theorem.** For absolute c>0 and all sufficiently large integers k one has f(k)≥c k^β. More precisely r_k(m)/m ≥1−C[k^(−a)+√(log(2m)/k^β)] with an absolute C. The conclusion about the harmonic sum also follows directly by translating a dense finite witness. No statement of priority or proof of the unrestricted comparison with log W₂(k) is made.

## A. The induction objective

Let E≥1 be a constant to be chosen at the end. U(t) asserts that for *every prime* b≥t⁴ one can remove at most E t^(−a)b residues of [b] so that all t-term progressions in the remainder unwrap. We prove U(k) by strong induction. A large right-hand side is harmless because all residues may be removed.

Given U(t), an interval [m] has a t-AP-free subset of relative deficit at most
\[
  A_1\left(E t^{-a}+\sqrt{E\log(2m)/t^\beta}\right). \tag{1}
\]
Here and below A_i are absolute constants independent of E. Indeed set L=log(2m), d=max(1, floor(sqrt(L/(E t^(1−a))))). We can assume the expression in parentheses is <1 since otherwise the assertion is trivial. This ensures d≤1+t^a/E and log(2d)=O(log t). Choose a prime b between B=max(t⁴,ceil(exp(L/d))) and 2B by Bertrand's theorem. Then b^d≥2m and log b≤L/d+O(log t). By U(t) the good digits T lose at most E t^(−a) per coordinate of [b]^d.

Choose an odd prime p in (t/2,t]. Some H⊂F_p of size ≤ceil(7 log p) meets the image of each nonconstant polynomial of degree ≤2 (at most p³ polynomials and at least p/2 distinct outputs per polynomial). Choose the least h with p^h>d b². Exclude all residues in Z/p^h with a digit in H; their relative fraction is at most h|H|/p ≪ (log b+log d+log t)/t. A uniformly random additive shift θ selects a set of at least the complementary expected size under the key x↦θ+∑x_i². On a nonconstant t-term grid progression x+jv the key is A+Bj+Cj², where 0<C=∑v_i²<d b²; B=2∑x_i v_i. At r=min(v_p(B),v_p(C))<h the digit numbered r is nonconstant of degree ≤2 modulo p (v_p(0)=∞). The first p positions therefore meet H. This precludes that progression in every shifted construction. The omission of points outside T^d and of points with excluded keys costs at most their summed losses on average, by the union bound.

Base-b encoding the survivors gives t-AP-free integers in [b^d]. Indeed the lowest digits of any t-AP unwrap by U(t), and subtracting their affine values then dividing by b gives another ordinary AP. Iterate, and use injectivity of the digit expansion. The total deficit is at most a constant times
\[
                     d E t^{-a}+\frac{L}{dt}+\frac{\log t}{t}.
\]
The chosen d makes this at most the right-hand side of (1), both when sqrt(L/(Et^(1−a)))<2 and when it is ≥2. Divide [b^d] into intervals of m points, discarding the last incomplete interval. Complete intervals cover ≥b^d/2 points, so one has at most twice the original deficit. Translate it into [m]. All bounded t are covered by enlarging A_1. This proves (1).

## B. Arbitrary circles with long-order steps

If U(t) holds for each t≤K, then Z/m admits a set avoiding all K-APs with step of order at least K, whose relative deficit satisfies
\[
  A_2\left(E K^{-a}+\sqrt{E\log(2m)/K^\beta}\right). \tag{2}
\]
This applies even for composite m. If m<K there are no such steps. Otherwise denote the expression in parentheses by δ. If δ≥1/16 use the empty set. Otherwise set R=ceil(1/δ), so 1/R≤δ and R≤1+K^a. First remove all points z of [m] at or beyond (1−2/R)m (cost ≤2/R+1/m), then remove the complement of an ordinary K-free set from (1).

Here is the localization argument used twice in this proof. Dirichlet pigeonholing of 0,d/m,…,Rd/m gives coprime A,q with 1≤q≤R and signed e=qd−Am satisfying |e|≤m/R. If the original step has order at least K and R<K, e is nonzero. Along a surviving AP representatives satisfy z_(i+q)−z_i=e because their range has width < m−|e|. If q=1 this is an ordinary AP, already excluded. Otherwise reverse the progression and negate the approximant if needed so e<0. The first q representatives divided by m are each within <1/q of the rotated q-grid z₀/m+jA/q on the circle. Some lies within [0,3/q] as an ordinary representative: for q≥4 choose a grid center in [1/q,2/q] and use the strict error, while for q≤3 the assertion is immediate. From that representative the next floor(K/q)−1 steps at time spacing q decrease by |e| and hence remain in [0,3m/q].

For each dyadic S≥2 up to R therefore impose an ordinary floor(K/(2S))-AP-free set in the initial [min(m,floor(3m/S)+1)] only. By (1) and S≤R<m, their summed cost, as a fraction of m, is at most a constant times
\[
  \sum_{S\text{ dyadic}}\left(E K^{-a} S^{a-1}
               +\sqrt{E\log(2m)/K^\beta}\, S^{\beta/2-1}\right).
\]
Both geometric series converge since a<1 and β<2. The floors change only an absolute constant: for K sufficiently large in terms of a alone, R≤1+K^a≤K/4. Bounded K uses the empty set and a fixed enlargement of A_2. All large-order APs are now hit. This proves (2).

## C. Closing the induction at the golden ratio

Given prime b≥k⁴ put Q=floor(k^a), S₀=k^(1−a). Take k large enough absolutely that Q≤k/4. As in section B, remove the end seam of relative cost O(1/Q), now in [b]. A nonzero d mod b has order b, so the same approximation and localized decreasing progression conclusions apply. The case q=1 should be retained since the purpose is to unwrap all survivors. For a dyadic denominator band S≤q<2S, S≥2, the nonaffine case has e=qd−Ab≠0 and gcd(e,p)=1 for each prime p|q because b>k and gcd(A,q)=1. The ordinary localized K=floor(k/(2S)) terms of signed step e in [0,3b/S] must be hit.

For S≤S₀, use the per-prime method. For every prime p≤2S choose the least p-power m_p≥K, so m_p<pK≤k. A translate of a hitting set of density ≤(3 log k+1)/K hits every K-AP of step coprime to p in Z/m_p. Existence follows from sampling ceil(3m_p log(m_p)/K) uniform residues and the union bound on at most m_p² progressions. Apply it only to representatives z≤3b/S. A uniformly random translate incurs this fraction of the localized band in expectation. Using π(2S)≪S/log(2S), the total small-band cost is
\[
  \ll \frac{\log k}{k}\sum_{S\le S_0\ {\rm dyadic}} S/\log(2S)
       \ll S_0/k=k^{-a}.
\]
Here log S₀=(1−a)log k, and the dyadic sum is ≪S₀/log(2S₀), by splitting at √S₀.

For S>S₀, take the same m_p but combine them into P=∏_{p≤2S}m_p. These prime powers are pairwise coprime and log(2P)≪S log(k)/log(2S)≪S since S>S₀. For the prime p dividing q, the order of e modulo m_p equals m_p≥K. Hence its order modulo P is ≥K. Every K-AP of that step hits the complement of the cyclic set in (2). Apply a uniformly translated copy of that complement just on z≤3b/S. Its expected cost as a fraction of all digits is at most
\[
 A_3\left(E k^{-a}S^{a-1} + \sqrt E\, k^{-\beta/2} S^{a/2}\right).
\]
The cyclic lemma uses (1) only for t≤K<k, so there is no circular dependence. Summing the two geometric series, the first from its smallest scale and the second from its largest, bounds the *total* large-band cost by
\[
 A_4 E\, k^{-a} S_0^{a-1}
    +A_4\sqrt E\, k^{-\beta/2}Q^{a/2}
 \le k^{-a}\bigl(A_4 E\, k^{-(1-a)^2}+A_4\sqrt E\bigr).
\]
The equality of exponents is β−a²=2a, using a²+a=1. The seam and small bands add A₅ k^(−a). Choose an absolute k₀ so A₄ k₀^(−(1−a)²)≤1/3. Choose E≥max(k₀^a,3A₅,9A₄²,1) also absorbing any already fixed absolute factors. Then the total expected deficiency is ≤E k^(−a) for all k≥k₀. Choose shifts achieving that bound. Every surviving nonzero modular k-AP must unwrap. The empty set supplies U(t) for t<k₀. This completes strong induction.

## D. Reciprocal sums and the remaining comparison

Let m=floor(exp(c k^β)) in (1), with fixed c>0 small in terms of the absolute constants. For large k take a k-AP-free A⊂[m] of size ≥m/2. A uniformly random integer translation in [2−m,m], intersected with [1,m], has expected reciprocal sum |A|H_m/(2m−1)≥H_m/4. This proves f(k)≫k^β. In particular Erdős 169 follows under the growth condition log W₂(k)=o(k^β). The needed unrestricted comparison is unproved. No assumption on the finiteness of f(k) is needed.

At the actual van der Waerden scale, use a nearby prime b to transfer a critical class. An elementary way to avoid needing a quantitative prime-gap input for this corollary is to retain only the preceding cubic sieve's majority-class argument or to specialize section C to arbitrary b coprime to 1,…,Q and sufficiently close to W₂(k)−1 (possible via the step Q! and the elementary exponential lower bound on W₂(k)). The golden power lower estimate itself uses only Bertrand's theorem. Public background: J. L. Gerver, Proc. AMS 62 (1977), 211–214; A. Walker, arXiv:2203.06045; Erdős Problems #169. The analytic statement is a manuscript deduction, with novelty and priority unassessed.

## E. A comparison at the actual two-color threshold

The project's guarded-interval theorem strengthens the direct translation result to
\[
 f(k)\ge (1-O(k^{-a}))\log W_2(k)+c' k^\beta .
\]
Here is the additional argument. Choose Q=floor(k^a), N=W₂(k)−1 and b the first integer congruent to 1 modulo Q! above (1+3/Q)N. The elementary random-coloring bound N≥exp(c k) implies Q!≪N/Q, whence b=N(1+O(k^(−a))). The proof of section C still applies to this b: a nonzero modular step cannot have order ≤Q since b is coprime to Q!, so the approximating e is nonzero; and no prime p dividing a candidate q≤Q divides b. These properties are all that section C used of the primality of the *outer* modulus. The auxiliary applications of (1) may continue to use primes.

Intersect the unwrapping set with a largest critical-color class of [N]. Its cardinality divided by b is at least 1/2−O(k^(−a)), and every nonzero cyclic k-AP would unwrap to an ordinary progression in that class. Trim its density ρ to ≤1/2 as needed. At any m≤b^j, interval-averaging of the j-digit product in Z/(b^j) gives r_k(m)≥mρ^j, by the first varying digit. Therefore the step profile g(x)=ρ^ceil(log(x)/log(b)) for x>1 integrates to ρ log(b)/(1−ρ) against dx/x. Section A supplies density ≥3/4 on every interval up to e^(c k^β) for sufficiently small fixed c. On that entire range it improves g by ≥1/4. The floor adjustment from r_k(floor(x))/floor(x) to r_k(floor(x))/x costs at most ∫₁^∞dx/x²=1 in the combined integral. Apply the project's guarded comparison f(k)≥(1−20/k)∫₁^∞ r_k(floor x)dx/x². This proves the displayed estimate. In particular, along any sequence on which f(k)/log W₂(k) tends to one, log W₂(k)/k^β must tend to infinity. The comparison uses the additional project lemma; the stand-alone absolute bound does not.
