# A quadratic digit sieve with exponent arbitrarily close to one quarter

Fix $0<r<1/4$. Uniformly in sufficiently large $k$ and primes $b>k^4$, one can discard $O_r(k^{-r})$ of the residues modulo $b$ so that any surviving quadratic trace of length $k$ unwraps into an ordinary integer-valued quadratic. Put $\lambda=k^{-r}$. The argument below refines sections 1–2 of the earlier quadratic-unwrapping manuscript. It only needs elementary quadratic exponential sums. A trace is ordered by integer time $0,\ldots,k-1$.

## A common denominator with small prime factors

Delete the end interval of width $\lambda b$. Detection of a missed interval by the trigonometric polynomial in section 1 of the original proof supplies $1\le h\ll1/\lambda$ with normalized quadratic exponential sum of modulus $\gg\lambda$. Let $X=\lfloor c k^2\lambda^2/\log(2k)\rfloor$, choosing the absolute constant $c>0$ sufficiently small. The same spacing bound following Dirichlet approximation of $2hC/b$ gives

$$
\lambda^2\ll 1/q'+\log(2k)/k+q'\log(2k)/k^2,\qquad q'\le X .
$$

Absorb its last term and use $r<1/4$ to absorb the middle term. Thus $q'\ll\lambda^{-2}$. The previously proved partial summation in classes modulo $2q'$ gives an integer $q\mid 2hq'$ and integers $u,v$ with $(q,u,v)=1$ satisfying
$$
qB=bu+E_1,\quad qC=bv+E_2,\quad |E_1|/b\ll\lambda^{-3}\log(2k)/k,\quad |E_2|/b\ll\lambda^{-2}\log(2k)/k^2.
$$
Indeed the denominator before the common-gcd reduction is $2hq'$, the error in its quadratic coefficient is $\le b/X$, and the linear error divided by $b$ is $O((q'+k^2/X)/(\lambda k))$. Let $\Delta=(|E_1|+4k|E_2|)/b$. Then $\Delta=o_r(\lambda)$, and $q\ll\lambda^{-3}=o(k)$. If $q=1$ the seam forces each ordinary representative increment to equal $E_1+(2n+1)E_2$. This unwraps the trace.

## A small representative with a regular derivative

For $q>1$, fix any prime $p\mid q$. Since $b$ is coprime to $q$, one of $E_1,E_2$ is a $p$-unit. For odd $p$ require $E_1+2nE_2$ to be a unit. This either holds identically or excludes one residue class modulo $p$. For $p=2$ require valuation at most one. This likewise holds identically when $E_1$ is odd; otherwise $E_2$ is odd and the condition fixes one parity. Write $I(n)$ for this indicator; its mean over $n\bmod q$ is at least $1/2$. Where an actual restriction occurs, $p$ does not divide $v$.

For any integer $h'\ne0$,
$$
\left|\sum_{n\bmod q} I(n)e\big(h'(v n^2+u n)/q\big)\right|\le 2\sqrt{2q(h',q)}.
$$
The discrete Fourier expansion of $I$ on the $p$-circle has coefficient absolute sum at most two. Each resulting complete sum has quadratic coefficient $h'v$ and linear coefficient $h'u+tq/p$. It vanishes unless $(h'v,q)$ divides the linear coefficient, by translating by $q/(h'v,q)$. In the case of a genuine restriction, every prime $l$ dividing both $v,q$ is different from $p$. The shift $tq/p$ is divisible by the full $l$-power in $q$, whereas $u$ is an $l$-unit. The nonvanishing condition forces the $l$-adic exponent of $(h'v,q)$ to equal that of $(h',q)$. The same holds without restriction, using $t=0$. Thus $(h'v,q)=(h',q)$ whenever such a sum is nonzero. Squaring its modulus and summing over argument differences gives at most $q(2h'v,q)\le2q(h',q)$.

Each arc of length $Cq^{-1/2}D(q)$ contains a point $(u n+v n^2)/q$ with $I(n)=1$, where $D(q)=\sum_{d\mid q}d^{-1/2}$ and $C$ is an absolute constant. For widths above one use the entire circle. For smaller widths $w$, place on the arc a triangular tent of integral $w/2$ and peak one. The Fourier coefficients have modulus $O(w\min(1,(|h'|w)^{-2}))$. The error around its constant term in the normalized sum is bounded by $O(q^{-1/2}D(q))$, since
$$
\sum_{h'\ge1}\sqrt{(h',q)}\,w\min(1,(h'w)^{-2})
\le \sum_{d\mid q}\sqrt d\sum_{j\ge1}w\min(1,(jdw)^{-2})\ll D(q).
$$
The main term is at least $w/4$. These bounds are translation-invariant on the circle. The factor $D(q)$ is at most $C_\epsilon q^\epsilon$ for any fixed $\epsilon>0$: writing the product over prime powers, all sufficiently large primes $p$ have $(1-p^{-1/2})^{-1}\le p^\epsilon$, and the finitely many smaller factors are bounded individually. For prime $q$ one has $D(q)=1+q^{-1/2}\le2$.

The real polynomial $E(n)=E_1 n+E_2 n^2$ is monotone on a consecutive interval containing at least $k/2-O(1)$ integer times. Traverse that interval from the larger value of $E$ towards its smaller value. Among its first $q$ times the perturbation $E(n)/(qb)$ varies by at most $\Delta$. The rational quadratic part $(un+vn^2)/q$ completes a full period there, and the constant term and fixed initial perturbation are merely a translation. Choose a target arc just above zero with a margin $2\Delta$ from zero. The previous paragraph yields some time $n_0$ among those $q$ for which $I(n_0)=1$ and the true least representative is at most $C'b(\Delta+q^{-1/2}D(q))$. When this bound exceeds $b$, the entire circle suffices.

Move from $n_0$ by successive signed jumps $\sigma 2q$, $\sigma=\pm1$, in the traversal direction. There are at least $K=\lfloor k/(16S)\rfloor$ available values whenever $S\le q<2S$ and $k$ is large. Along this subsequence the actual representatives follow an ordinary polynomial
$$
F(j)=z_{n_0}+Uj+Vj^2,\qquad U=2\sigma(E_1+2n_0E_2),\quad V=4qE_2.
$$
Successive proposed increments are congruent to the actual increments and are $O(\Delta b)<\lambda b$. Two representatives outside the end seam cannot wrap on such an increment. The monotone traversal ensures that this entire polynomial remains in the same initial short interval. For odd $p$, $v_p(U)=0$; for $p=2$, $v_p(U)\le2$. In either case $v_p(V)>v_p(U)$ (with $v_p(0)=\infty$). Consequently all $K$ terms are distinct modulo the least $p$-power $m_p\ge4K$ by factoring $F(i)-F(j)$. These terms can be eliminated by a hitting set on that prime-power circle.

## Cost of the localized hitting sets

Choose $H=\lceil C_1/\lambda\rceil$ so that $H\ge 2h$ for all the detected frequencies and $H^2$ exceeds the uniform upper bound on $q'$. For every dyadic band $S\le q<2S$, there are two cases.

1. If some $p\mid q$ has $p\le H$, use any such prime. There are at most $\min(2S,H)$ candidate primes. The possible starting fractions are at most $O(\lambda+S^{-1/2+1/12})$.
2. Otherwise $q\mid q'$ because $(q,2h)=1$. Moreover $q$ is prime: two prime factors counted with multiplicity would give $q>H^2$. Thus $S\ll\lambda^{-2}$, the number of possible primes is at most $2S$, and the starting fraction is $O(\lambda+S^{-1/2})$.

For each case, band, and candidate prime, there are at most $m_p^3$ polynomial traces with integer coefficients. A set of density $O(\log(2k)/K)$ meeting every trace with $K$ distinct values exists by independent sampling and the union bound, since $4K\le m_p<4pK=O(k)$. Independently translate the hitting set modulo $m_p$, applying it only on representatives in the indicated initial interval. The expected cost is at most its relative density times the relative width of that interval (increase by $1/b$ for integer endpoints). A translate still hits every such polynomial trace. Suitable shifts therefore enforce all the exclusions with at most the sum of these costs.

Summing over dyadic $S\ll\lambda^{-3}$, and allowing one factor of $\log(2k)$ for sampling, gives the following costs. For case 1, the seam-width contribution is $O(k^{-1}\log(2k)\lambda H\lambda^{-3})$; the discrepancy contribution is $O(k^{-1}\log(2k) H(\lambda^{-3})^{1/2+1/12})$. Both are $O(k^{-1}\log(2k)\lambda^{-3})$. For case 2 sum only through $S\ll\lambda^{-2}$. Its contributions are $O(k^{-1}\log(2k)[\lambda(\lambda^{-2})^2+(\lambda^{-2})^{3/2}])$, of the same order. All endpoint roundings are absorbed since $b>k^4$. Finally $k^{-1}\log(2k)\lambda^{-3}=o_r(\lambda)$ for $r<1/4$. This proves the stated unwrapping bound. One can also take $\lambda=A(\log(2k)/k)^{1/4}$ with large absolute $A$, keeping $\Delta$ strictly below the seam.

## Consequences for reciprocal mass

Use this exponent $r$ in sections 3–4 of the earlier manuscript. For $r$ sufficiently close to $1/4$ from below the three-band inequalities hold with
$$
a^2+(1-2r)a-(1-r)=0,\qquad \beta=1+a+r.
$$
Indeed $s=(1-a)/a=(a-r)/(1-r)$ and the three exponent balances coincide. As $r\uparrow 1/4$ the positive root tends to $(\sqrt{13}-1)/4$, hence $\beta\to 1+\sqrt{13}/4$. For every fixed $\epsilon>0$ this proves $f(k)\gg_\epsilon k^{1+\sqrt{13}/4-\epsilon}$ for sufficiently large $k$. No claim of an attained endpoint, priority, or a bound on the unrestricted growth of $W_2(k)$ is needed here.
