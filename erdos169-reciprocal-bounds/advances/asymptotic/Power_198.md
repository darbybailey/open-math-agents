# Dense sets avoiding long progressions and a harmonic exponent of 1.98

Let \(f(k)\) be the supremum of the harmonic mass of sets of positive integers avoiding nonconstant \(k\)-term arithmetic progressions. The following is a manuscript deduction. The numerical checks accompanying it illustrate the constructions and parameter choices. The proof for arbitrary \(k\) is analytic.

**Theorem.** There are absolute constants \(c>0\) and \(k_0\) with
\[
      f(k)\ge c k^{99/50}\qquad(k\ge k_0).
\]
Indeed for every fixed \(\delta>0\) some interval of length at least \(\exp(c_\delta k^{99/50})\) admits a \(k\)-progression-free subset of density at least \(1-\delta\). The result on the harmonic sum implies divergence in Erdős 169 under the extra condition \(\log W_2(k)=o(k^{99/50})\). The growth of \(W_2(k)\) in general remains outside this argument. No historical priority is claimed.

We use the linear induction of sections 3–4 of the companion manuscript *A quadratic sieve for Erdős 169* (see the project link in the sources). Two refinements yield the exponent: a better cutoff according to the prime factors of a quadratic approximating denominator, and explicit estimates at five further polynomial degrees using published inverse estimates for large Weyl sums.

## 1. Improved quadratic digit deficit

A digit alphabet unwraps degree \(D\) traces if every length-\(k\) modular polynomial trace of degree at most \(D\) lying in the alphabet, on taking least nonnegative representatives, is an ordinary integer-valued polynomial trace of degree at most \(D\). Write \([b]=\{0,\ldots,b-1\}\). For an odd prime \(b\ge k^4\), we claim the omitted fraction in a quadratic unwrapping alphabet can be taken to be \(O(k^{-1/5})\).

Set \(\lambda=A k^{-1/5}\), with a sufficiently large fixed absolute \(A\). Delete the top interval of normalized length \(\lambda\). Section 1 of the companion proof, with its same kernels and \(X=\lfloor k^2\lambda^3\rfloor\), supplies a primitive simultaneous denominator \(q\) for a surviving quadratic trace with ordinary coefficients \(B,C\) modulo \(b\). It gives integers \(h\ll\lambda^{-1}\), \(q'\ll\lambda^{-2}\), \(q\mid 2h q'\) and integers \(u,v\) satisfying
\[
 E_1=qB-bu,\quad |E_1|\ll b\lambda^{-4}/k,\qquad
 E_2=qC-bv,\quad |E_2|\ll b\lambda^{-3}/k^2,\qquad
 \gcd(q,u,v)=1 .
\]
The proof uses \(\log k/k=o(\lambda^2)\) and \(\lambda^3\log k=o(\lambda^2)\), which hold for this choice. The implied constants are independent of the fixed choice of \(A\). The largest increment used in unwrapping has absolute value \(O(b\lambda^{-4}/k)\), strictly below the seam width \(b\lambda\) upon choosing \(A\) large. Thus the surviving trace unwraps if \(q=1\).

For \(q>1\), choose a sufficiently large \(C_0\), put \(H=C_0/\lambda\), and split into two cases.

1. If some prime \(p\le H\) divides \(q\), the bound \(q\ll\lambda^{-3}\) allows a subsequence length \(K=\lfloor c_0 k\lambda^3\rfloor\) for a sufficiently small absolute \(c_0>0\).
2. If every prime dividing \(q\) exceeds \(H\), then \(\gcd(q,2h)=1\) and \(q\mid q'\). We can use a prime \(p\ll\lambda^{-2}\) and a longer subsequence of length \(K=\lfloor c_0 k\lambda^2\rfloor\).

For any prime \(p\mid q\), at least one of \(E_1,E_2\) is a unit mod \(p\). If \(p\) is odd, some \(r\in\{0,1\}\) makes \(E_1+2rE_2\) a unit. If \(p=2\), one can instead make its valuation at most one. The representatives at times \(r+2qj,0\le j<K\), form the ordinary quadratic \(z_r+Uj+Vj^2\), with \(U=2(E_1+2rE_2)\) and \(V=4q E_2\). This follows by summing its seam-controlled increments. Then \(v_p(V)>v_p(U)\) (including \(V=0\)) and \(p^{v_p(U)}\le4\). These \(K\) representatives are distinct modulo the smallest \(p\)-power \(m_p\ge4K\), since the valuation of a difference equals \(v_p(j-l)+v_p(U)\).

In each case, for each candidate prime remove the inverse image of a translated hitting set modulo \(m_p\) of density \(O(\log k/K)\) meeting every integer polynomial trace of degree at most two with \(K\) distinct values. Uniform sampling and the union bound over \(m_p^3\) coefficient triples show existence, since \(m_p=O(k^2)\). Choose the shifts so the total removed fraction is at most the sum of these densities. Translations preserve the class of traces. In the first case \(\pi(H)\ll\lambda^{-1}/\log k\) gives cost \(O(\lambda^{-4}/k)\). In the second case \(\pi(C\lambda^{-2})\ll\lambda^{-2}/\log k\) gives the same cost. Including the seam proves the claim.

Consequently we may take \(r=1/5\) in the companion sections 3–4. For clarity, their three denominator bands use a transition at \(S=k^s\), where the fast and slow estimates meet. The relations needed in that proof are
\[
 a^2+(1-2r)a-(1-r)=0,\qquad
 s=(1-a)/a=(a-r)/(1-r).
\]
They give \(a=(\sqrt{89}-3)/10\). In particular \(0<1-a<s<a<1,\ a+r<1\); the geometric sums and induction's strict contraction have the same signs as in that proof. This yields linear unwrapping with omitted fraction \(O(k^{-a})\) and quadratic unwrapping with omitted fraction \(O(k^{-1/5})\). Using these two exponents alone gives the intermediate harmonic exponent \(1+a+1/5=(9+\sqrt{89})/10\).

## 2. Explicit exponents for higher-degree digits

Fix \(d\ge3\). Put \(D_d=\min(2^{d-1},2d(d-1))\). For any fixed
\[
       0<s<\min\{1/D_d,\,1/(d+4)\},
\]
a prime radix \(b\ge k^4\) admits a degree-\(d\) unwrapping alphabet with deficit \(O_{d,s}(k^{-s})\).

To prove this, set \(\lambda=k^{-s}\) and omit the top seam of this width. A surviving polynomial misses a circular interval. The Fourier-kernel argument at the start of the companion manuscript applies in every degree: there is an integer \(1\le h\ll1/\lambda\) at which the length-\(k\) exponential sum for its phase \(hP(n)/b\) has modulus at least \(c\lambda k\). Use indices \(1,\ldots,k\), shifting the argument of the polynomial first if necessary. A constant phase coefficient does not affect the modulus.

Apply Brandes–Chen–Shparlinski, *Local mean value estimates for Weyl sums*, Lemma 7.2 (cited below). Its large-value threshold holds with fixed positive slack because \(s<1/D_d\). For the simultaneous approximation to the coefficients \(hA_i/b\), it supplies pairwise coprime positive integers \(q_2,\ldots,q_d\) with
\[
 R=\prod_{i=2}^d q_i^{1/i}\le \lambda^{-1}k^{o(1)} .
\]
For \(i\ge3\), each \(q_i\) is \(i\)-full: every prime factor divides it to order at least \(i\). If \(Q_0=\prod_{i=2}^d q_i\), the published errors satisfy
\[
 |hA_j/b-a_j/Q_0|\le \lambda^{-d} k^{-j+o(1)}R^{-d}.
\]
The coefficients may first be reduced modulo one and the removed integers absorbed in \(a_j\). Since \(Q_0\le R^d\), the denominator \(q=hQ_0\) gives \(qA_j=b a_j+e_j\) with \(|e_j|\le b\lambda^{-d}k^{-j+o(1)}\). Divide the common gcd of \(q,a_1,\ldots,a_d\), also dividing the errors. The reduced \(q\) is at most \(\lambda^{-(d+1)}k^{o(1)}\) and every prime dividing it is at most \(\lambda^{-2}k^{o(1)}\). In fact a prime from \(h\) is at most \(O(1/\lambda)\), a prime from \(q_2\) is at most \(R^2\), and a prime from any \(q_i\), \(i\ge3\), is at most \(R\). This distinction between a denominator and its prime factors is essential for the numerical exponent.

Write \(E(x)=\sum_{i=1}^d e_i x^i\). When \(q=1\), its unit-time increments are \(O_d(b\lambda^{-d}k^{-1+o(1)})<b\lambda\), so the ordinary representatives unwrap. For \(q>1\), choose any \(p\mid q\). Since \(q<b\) and the approximation is primitive, at least one \(e_i\) is a unit modulo \(p\). Let \(V=d!\prod_{j=1}^{d-1}j!\), the determinant of \((i t^{i-1})_{0\le t<d,1\le i\le d}\). We may use test points \(1,\ldots,d\) instead, with the same determinant. The adjugate identity guarantees some \(r\) among them with \(v_p(E'(r))\le v_p(V)\).

For \(n=r+qVj\), the representatives follow an ordinary integer polynomial in \(j\) with linear coefficient \(U=V E'(r)\) and higher coefficients divisible by \(qV^2\). Indeed the increment equals \([E(n+qV)-E(n)]/q\) modulo \(b\), its absolute value is \(O_d(b\lambda^{-d} k^{-1+o(1)})<b\lambda\), and endpoints avoid the seam. The difference between two values of this ordinary polynomial at \(j,l\) has valuation \(v_p(j-l)+v_p(U)\). We have \(p^{v_p(U)}\le V^2\). These values are therefore distinct modulo the smallest \(p\)-power \(m_p\ge V^2 K\) if \(0\le j<K\).

Precisely, choose fixed \(\epsilon>0\) so small that \((d+4)s+3\epsilon<1\), and take \(K=\lfloor k^{1-(d+1)s-\epsilon}/(2V)\rfloor\). For large \(k\), all the subsequence times fit inside \([1,k]\), and all possible \(p\) are bounded by \(k^{2s+\epsilon}\). For each such prime choose and translate a hitting set modulo \(m_p\) as in section 1, now union bounding over \(m_p^{d+1}\) traces. Its relative cost is \(O_d(\log k/K)\). The union of all these sieves costs at most \(k^{-1+(d+3)s+2\epsilon+o(1)}=O(k^{-s})\). This proves the higher-degree claim.

## 3. Dimension and degree iteration

Call \(\gamma\) available in degree \(D\) when every fixed density deficit \(\delta>0\) is achievable on an interval of size at least \(\exp(c_{D,\delta} k^\gamma)\) while excluding every nonconstant ordinary, integer-valued polynomial trace of degree at most \(D\) and length \(k\).

The starting exponent 1 is available in every fixed degree \(D\). Let \(k/2<p\le k\) be prime, \(p>D\), and take \(m=\lfloor\exp(c k)\rfloor\). Some set \(H\subset\mathbb F_p\) of size \(O_D(\log k)\) intersects the image of every nonconstant polynomial of degree at most \(D\): each image has at least \(p/D\) elements and there are at most \(p^{D+1}\) polynomials. Restrict \(n\in[m]\) by requiring that every one of the low \(t\) base-\(p\) digits of \(D!n+\theta\) avoid \(H\); choose \(p^t>C_Dm\) minimally. Averaging over \(\theta\bmod p^t\) loses at most \(t|H|/p=O_D((\log m+\log k)/k)\) of the interval. Given any nonconstant integer-valued polynomial taking its first \(k\) values in \([m]\), the coefficients of \(D!P\) are integers bounded by \(C_Dm\) using its first \(D+1\) values. At the least valuation of the nonconstant coefficients the corresponding base-\(p\) digit of \(D!P+\theta\) is a nonconstant polynomial modulo \(p\) up to an additive constant. Its trace meets \(H\). Taking \(c\) small proves the base.

If \(\gamma\) is available in degree \(2D\) and degree \(D\) admits a digit unwrapping exponent \(s_D\), then \(\gamma+s_D\) is available in degree \(D\). Choose dimension \(l=\lfloor c_0 k^{s_D}\rfloor\) and a prime radix \(b\asymp\exp(c_1 k^\gamma)\). Restrict each digit to the degree-\(D\) unwrapping alphabet. This loses at most \(O_D(l k^{-s_D})\). On the vector of digits impose a second restriction requiring \(\theta+\sum x_i^2\) to belong to a degree-\(2D\) trace-free set in \([0,2lb^2]\). A set with deficit \(\delta/8\) is available on this entire interval by partitioning a sufficiently long interval supplied by the induction hypothesis into complete subintervals: choose \(c_1\) small enough that those cover at least half the larger interval, and start with deficit \(\delta/16\). Averaging \(\theta\) uniformly in \([0,lb^2]\) costs at most \(\delta/4\). Choose \(c_0\) sufficiently small. On a scalar degree-\(D\) trace, the least digit is an ordinary polynomial of that degree. Subtract it and divide by \(b\). The quotient is again integer-valued, by Newton interpolation at the first \(D+1\) consecutive points. Repeat through the digits. Any nonconstant vector trace gives a nonconstant sum of squares polynomial of degree at most \(2D\), by positivity of the leading coefficient at twice the largest coordinate degree. The second restriction excludes it.

Start at degree 128. Apply the implication for \(D=64,32,16,8,4,2,1\). Use \(s_1=(\sqrt{89}-3)/10, s_2=1/5\), and for the remaining degrees use \((1-10^{-4})/D_d\). All the strict conditions of section 2 hold. Then
\[
 1+a+\tfrac15+(1-10^{-4})(1/8+1/112+1/480+1/1984+1/8064)>1.98002>99/50 .
\]
A uniformly translated interval witness of length \(m\) and density at least 1/2, cropped to \([1,m]\), has expected harmonic mass at least \(H_m/4\). This completes the proof.

For every fixed \(\gamma\) strictly below
\[
 (9+\sqrt{89})/10+\sum_{j=2}^{\infty}
   1/\min(2^{2^j-1},2^{j+1}(2^j-1))=1.98007902\ldots,
\]
the same finite iteration gives \(f(k)\gg_\gamma k^\gamma\). This does not establish the endpoint. Further combining the construction with the guarded critical-color comparison of the companion paper gives
\(f(k)\ge (1-O(k^{-a}))\log W_2(k)+c k^{99/50}\): take the maximum of the critical density profile (at most 1/2) and the present density 3/4 on the dense interval, and integrate exactly as in the companion's section 4.

## Sources and proof status

The project manuscripts give the linear induction, the quadratic frequency detector and the earlier 1.77803 exponent. The integer-valued polynomial and squared norm construction continues the line of work of Behrend and Rankin. The inverse theorem in section 2 is a published external input. Run the accompanying check script with ordinary Python to reproduce the finite algebraic checks. This exposition and its deductions have not been externally refereed or fully formalized in Lean.

- [Companion quadratic paper](https://github.com/darbybailey/open-math-agents/blob/40a74e7ca71416420df2fdb92e235d7cad51aa41/erdos169-reciprocal-bounds/asymptotic/Quadratic_unwrapping.md) and [linear induction](https://github.com/darbybailey/open-math-agents/blob/40a74e7ca71416420df2fdb92e235d7cad51aa41/erdos169-reciprocal-bounds/asymptotic/Golden_bootstrap.md).
- J. Brandes, C. Chen and I. E. Shparlinski, [*Local mean value estimates for Weyl sums*](https://research.chalmers.se/publication/543749/file/543749_Fulltext.pdf), Lemma 7.2 and the threshold exponent specified at the beginning of section 7, building on R. C. Baker and subsequent refinements.
- [Erdős problem 169](https://www.erdosproblems.com/169), J. L. Gerver (1977), and [A. Walker](https://arxiv.org/abs/2203.06045) for the reciprocal-sum problem. For a separate proof of a \(\exp(\Theta(k\log k))\) constant-density scale, see [W. Sawin's digit example](https://mathoverflow.net/questions/419305/can-we-do-better-than-random-when-constructing-dense-k-ap-free-sets).
