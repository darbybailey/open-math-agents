# A higher-degree inverse Weyl estimate and the harmonic exponent

Darby Bailey McDonough, with AI assistance. Research manuscript.

Let $f(k)$ be the supremum of the reciprocal sums of subsets of the positive integers that avoid nonconstant $k$-term arithmetic progressions. Assuming the simultaneous inverse estimate in Xiyu Hu's September 2026 preprint (Theorem 1.3, arXiv:2609.02478v1), the project's degree-doubling argument gives
$$
 f(k)\gg_\gamma k^\gamma\qquad\text{for every fixed }\gamma<\Gamma,
 \qquad \Gamma=2+\frac18+\sum_{j=3}^\infty\frac1{2^j(2^j-1)}.
$$
In particular the exponent 2.14836 is available. The series gives $2.1483618\ldots$; the endpoint is excluded. The earlier manuscript's corresponding limit was $2.1366809\ldots$. This extension depends on a preprint estimate and on the project's cited analytic lemmas. The rational checks accompanying it verify the exponent arithmetic. Hu’s [formalization audit](https://github.com/hxypqr/improved-weyl-bounds-short-intervals/blob/main/MANUSCRIPT_AUDIT.md) identifies the critical Vinogradov mean value theorem and Baker’s denominator compression as the external inputs for his Theorem 1.3.

The same hypotheses give $f(k)/\log W_2(k)\to\infty$ if $\log W_2(k)=o(k^\gamma)$ for any fixed $\gamma<\Gamma$. The comparison at unrestricted $W_2(k)$ remains open. The quantities here concern $k\to\infty$ and do not change the finite certificates.

## Higher-degree digit estimate

Fix an integer $d\ge8$, a real $0<s<1/[d(d-1)]$, and any prime $b>k^4$. There is an alphabet of density $1-O_{d,s}(k^{-s})$ in $\{0,\dots,b-1\}$ with the following property. If the least representatives of a modular polynomial of degree at most $d$ at $1,\dots,k$ all lie in the alphabet, then these representatives form an ordinary polynomial trace of degree at most $d$. All constants may depend on the fixed degree and exponent.

Put $\lambda=k^{-s}$. Delete the top seam of width $\lceil\lambda b\rceil$. Write the modular polynomial in ordinary powers as $P(n)=A_0+\sum_{j=1}^d A_j n^j$. For integer-valued polynomial input this representation modulo $b$ exists because $b>d$ for large $k$. The missing-interval Fourier detector in the [project's digit proof](https://github.com/darbybailey/open-math-agents/blob/b701e22f85d8362adca71606580d5aa6c58b7b06/erdos169-reciprocal-bounds/advances/asymptotic/Power_198.md) yields some $1\le h\ll\lambda^{-1}$ such that the length-$k$ Weyl sum for $hP/b$ has magnitude $\gg k\lambda$. Choose $\eta>0$ small compared to both $1/[d(d-1)]-s$ and $1-(2d+3)s$. The latter difference is positive for every $d\ge8$.

Apply [Hu, Theorem 1.3](https://arxiv.org/abs/2609.02478v1) with $N=k$ and amplitude a fixed positive multiple of $k\lambda$. Its hypothesis holds for large $k$ by the strict slack in $s$. The theorem supplies a common denominator at most $O(k^{ds+\eta})$ and errors in the multiplied coefficients of size $O(k^{ds-j+\eta})$. Multiply the denominator by $h$ to approximate $A_j/b$ and divide by the common gcd of this new denominator and all numerators. Thus for integers $q,a_j$ and $E_j=qA_j-ba_j$,
$$
 1\le q\le Q:=\lceil k^{(d+1)s+2\eta}\rceil,
 \quad \gcd(q,a_1,\dots,a_d)=1,
 \quad |E_j|\ll b k^{ds-j+\eta}.
$$
This step uses no factorization theorem for the denominator. The extra $\eta$ in $Q$ absorbs fixed constants. In particular $Q=o(k)$.

Put $E(x)=\sum_{j=1}^d E_j x^j$. Its derivative has magnitude $O_d(bk^{ds-1+\eta})$ on $[1,k]$. When $q=1$, each ordinary unit step of $E$ is smaller in absolute value than the deleted seam. Since its increment agrees with that of $P$ modulo $b$, the surviving least representatives change by exactly that integer. This proves the desired property for $q=1$.

For $q>1$ choose a prime $p\mid q$. Because $q<b$ and $b$ is prime, at least one $E_j$ is a unit modulo $p$. Set $V=d!\prod_{j=1}^{d-1}j!$. The integer matrix $(j r^{j-1})_{1\le r,j\le d}$ has determinant $V$. Multiplying by its adjugate shows that some $r\in\{1,\ldots,d\}$ satisfies $v_p(E'(r))\le v_p(V)$. Otherwise every component of $V(E_1,\ldots,E_d)$ would be divisible by $p^{v_p(V)+1}$.

Set $K=\lfloor k/(2VQ)\rfloor$. All times $r+qVt$, $0\le t<K$, are in $[1,k]$ for large $k$. For successive such times the integer $[E(n+qV)-E(n)]/q$ is congruent modulo $b$ to the increment in $P$ and has magnitude $O_d(bk^{ds-1+\eta})<b\lambda$. Indeed the integer polynomial with coefficients $a_j$ changes by a multiple of $q$ when the time advances by $qV$. Each endpoint avoids the seam, so no modular wrap can alter this increment. Thus the least representatives on the subsequence are values of the ordinary integer-coefficient polynomial
$$
 F(t)=z_r+[E(r+qVt)-E(r)]/q ,
$$
where $z_r$ is the initial representative. Its linear coefficient $U=VE'(r)$ has valuation at most $2v_p(V)$, and every coefficient of higher order is divisible by $qV^2$. For $t\ne u$,
$$
 v_p(F(t)-F(u))=v_p(t-u)+v_p(U).
$$
It follows that these $K$ residues are distinct modulo the least power $m_p$ of $p$ at least $V^2K$.

For each prime $p\le Q$, fix a set in $\mathbb Z/m_p\mathbb Z$ meeting each of its integer polynomial traces of degree at most $d$ with $K$ distinct values at times $0,\ldots,K-1$. A uniform random sample of $\lceil (d+2)m_p\log(m_p)/K\rceil$ residues with replacement suffices by the union bound over at most $m_p^{d+1}$ polynomials. In particular there exists a hitting set of density $O_d(\log k/K)$, since $V^2K\le m_p< pV^2K\ll_d k$. Every translate is also a hitting set, by changing the constant coefficient. Choose one translate whose inverse image in $[0,b-1]$ occupies at most this same proportion, by averaging. Delete those digits for each prime $p\le Q$.

There are at most $Q$ masks, and their total relative cost is
$$
 O_d(Q\log k/K)=O_d(k^{-1+2(d+1)s+4\eta}\log k)=o(k^{-s})
$$
on choosing $4\eta<1-(2d+3)s$. These deletions exclude the $q>1$ subsequence just constructed. Together with the seam they prove the stated digit estimate.

## Transfer to the harmonic sum

Use the existing [quadratic digit estimate](https://github.com/darbybailey/open-math-agents/blob/b701e22f85d8362adca71606580d5aa6c58b7b06/erdos169-reciprocal-bounds/advances/asymptotic/Regular_quadratic_images.md), its [linear induction](https://github.com/darbybailey/open-math-agents/blob/b701e22f85d8362adca71606580d5aa6c58b7b06/erdos169-reciprocal-bounds/advances/asymptotic/Transfer.md) and the degree-four estimate of the earlier proof. The degree-one and degree-two digit exponents can have sum arbitrarily close to one from below. The degree-four exponent can be arbitrarily close to $1/8$ from below.

The starting dense-interval exponent is 1 in every fixed degree. A digit unwrapping estimate of exponent $s_d$ adds $s_d$ when descending from degree $2d$ to degree $d$ by the squared-norm construction. After finitely many descents, this gives a progression-free set of density at least $1/2$ on an interval of length at least $\exp(c_\gamma k^\gamma)$ for every fixed $\gamma<\Gamma$. All degrees are fixed before $k$ grows. Translating and cropping that dense set produces harmonic mass at least a constant times the logarithm of its length, as in the previous construction. This proves the stated implication.

Run the companion `check_higher_degree.py` for the explicit exponent 2.14836 and bounds on the infinite series.
