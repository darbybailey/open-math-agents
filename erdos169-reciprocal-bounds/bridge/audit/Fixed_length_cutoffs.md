# What the fixed-length density theorem supplies for Erdős 169

Write $r_k(n)$ for the greatest cardinality of a subset of $[1,n]$ containing no nonconstant arithmetic progression of length $k$, and $F_k(X)$ for the greatest reciprocal sum over these subsets of $[1,X]$. The quantitative density estimate reported by OpenAI is that for every fixed $k\ge3$ there are $C,c,e>0$, depending on $k$, with
$$r_k(n)\le Cn\exp[-c(\log n)^e].$$
Constants may be increased to cover small $n$. The following statements about this estimate assume it holds and distinguish fixed-$k$ consequences from uniform ones. They do not require the new power-bound manuscript.

## A finite weighted optimum to any additive tolerance

For $\eta>0$ set
$$
D=C\Gamma(1+1/e)(2/c)^{1/e},\qquad
X_k(\eta)=\left\lceil 2\exp\left(\left[(2/c)\log(1+D/\eta)\right]^{1/e}\right)\right\rceil .
$$
Then $0\le f(k)-F_k(X_k(\eta))<\eta$. Indeed for any admissible set $A$,
$$
\sum_{n\in A,\,n>X}\frac1n
=\int_X^\infty \frac{|A\cap(X,t]|}{t^2}\,dt
\le \int_X^\infty \frac{r_k(\lfloor t\rfloor)}{t^2}\,dt .
$$
For $t\ge X\ge2$ use $\lfloor t\rfloor\ge t/2$. With $u_0=\log(X/2)$ the last integral is bounded by
$$
C\int_{u_0}^\infty e^{-cu^e}\,du
\le e^{-(c/2)u_0^e} C\int_0^\infty e^{-(c/2)u^e}\,du
=D e^{-(c/2)u_0^e}<\eta .
$$
The displayed upper bound on the tail holds uniformly for all $A$ at this $k$, so taking the supremum preserves the strict estimate.

Taking $\eta=1$ proves that Erdős 169 is equivalent to $F_k(X_k(1))/\log W_2(k)\to\infty$, since $W_2(k)\ge k$. The cutoff is explicit in the density constants. The fixed-$k$ theorem alone does not supply a suitably small cutoff relative to $W_2(k)$. In section 1.4 the paper states $W_r(k)\le\exp(A_k(2+\log r)^{A_k})$, quasipolynomial in the number of colors $r$ for fixed progression length $k$. This is a different limiting regime from $r=2$, $k\to\infty$. The positive absolute power result $f(k)\gg k^\gamma$ would imply full divergence if the uniform estimate $\log W_2(k)=o(k^\gamma)$ were available.

## An exact information limit for experiments on predetermined scales

The restriction on the cutoff has mathematical content. For **any prescribed sequence of finite experimental depths** $T_k\ge1$ (each $T_k$ may be arbitrarily large), one can construct two abstract scalar models agreeing for every $n\le w_k^{T_k}$ at each $k$, satisfying the same fixed-$k$ quantitative density upper bound, yet having normalized reciprocal-density integrals tending respectively to one and to infinity. These are profiles of numerical inequalities, not claims about real AP-free sets.

Choose $A_k=k$, $t_k=\lceil T_k\rceil+2$, $z_k=2^{-t_k}$, $M_k=k/z_k$. Take integers $B_k\ge k$ growing sufficiently fast that $B_{k+1}\ge (k+1)M_k B_k$ and $B_k/k^C\to\infty$ for every fixed $C$. Set $w_k=2^{B_k}$, $L_k=\log w_k$, $u=\log x/L_k$. Define
$$
d_k(u)=\lfloor u\rfloor+\min(1,A_k\{u\}),\qquad
h_k(u)=2^{-d_k(u)},\qquad H_k(u)=\max(h_k(u),z_k 2^{-u/M_k}).
$$
The following checks specify how much information the two models share.

1. Both profiles are continuous and nonincreasing, equal to one at zero, and have density one-half at $u=1$. Their first scale below one-half has infimum one. Throughout $0\le u\le T_k$, $h_k(u)\ge 2^{-\lceil T_k\rceil}>z_k$, hence $h_k=H_k$ there.
2. Both obey the product lower inequality $h(u+v)\ge h(u)h(v)$. For the first, use $d_k(u)=\inf_{j\in\mathbb Z_{\ge0}}[j+A_k(u-j)_+]$, a subadditive function. For the second, a product involving its tail is at most $z_k2^{-(u+v)/M_k}$, using $h_k(u)\le2^{-u}\le2^{-u/M_k}$. Both profiles majorize the critical-set product $2^{-\lceil u\rceil}$. Both have density tending to one on intervals of size $\exp(k^C)$ for every fixed $C$, since $h_k(u)\ge2^{-k u}$ and $k^{C+1}/B_k\to0$.
3. For each $h=h_k,H_k$, the integer cardinality analogue $R_k(n)=\lceil n h(\log n/L_k)\rceil$ is nondecreasing in $n$ and in $k$, is between one and $n$, and is subadditive in $n$. Indeed $x h(\log x/L_k)$ is continuous with slopes between zero and one on its smooth pieces: the uncapped $d_k$ slope gives a power $x^{1-A_k/B_k}$, the plateau gives a linear function, and the alternative gives a power $x^{1-1/(B_k M_k)}$. The relative density is nonincreasing, giving subadditivity before and after upward integer rounding. Monotonicity in $k$ follows from $h_{k+1}(\log n/L_{k+1})\ge 2^{-(k+1)\log n/L_{k+1}}\ge2^{-\log n/(M_k L_k)}\ge H_k(\log n/L_k)$. Both satisfy the *same* fixed-$k$ estimate with $C=2,e=1,c=1/(B_k M_k)$, since $R_k(n)\le2 n^{1-1/(B_k M_k)}$.
4. Put $J_k=\int_1^\infty R_k(\lfloor x\rfloor)dx/x^2$. The slope bound and integer rounding give $|J_k/L_k-\int_0^\infty h(u)du|\le1/L_k$. Direct integration of the first profile gives
$$
\int_0^\infty h_k(u)du
=\sum_{j\ge0}2^{-j}\int_0^1 2^{-\min(1,A_kv)}dv
=1+\frac{1/\log 2-1}{A_k}.
$$
For the second profile the integral lies between $k/\log 2$ and $k/\log 2+\int h_k$, by integrating its tail. Hence their normalized integrals have the announced incompatible limits.

In the actual AP problem $J_k$ is an upper bound on $f(k)$ by integration; the project's [guarded comparison](https://github.com/darbybailey/open-math-agents/blob/40a74e7ca71416420df2fdb92e235d7cad51aa41/erdos169-reciprocal-bounds/asymptotic/Guarded.md) gives $f(k)\ge(1-O(1/k))J_k$ for large $k$. The model shows precisely why even testing every scale up to a preassigned $w_k^{T_k}$ cannot settle the area problem from monotonicity, products, and the form of a fixed-$k$ density bound alone. The explicit cutoff theorem above instead adapts to the actual density constants, or one could use structural information specific to arithmetic progressions beyond these scalar inequalities.

## A slow large-$n$ lower envelope gives the same obstruction

The same construction can incorporate a substantial lower bound in the other direction, $R_k(n)\ge n2^{-(\log_2 n)^{1/k}}$. For each fixed $k$ this eventually dominates $n\exp[-c(\log n)^a]$ for every $a>1/k$ and $c>0$. This is a lower envelope imposed on the synthetic models.

Enlarge $B_k$ to satisfy $B_k\ge \max(k^k,2^k(t_kM_k)^{k-1},k^2 k!/(\log 2)^k)$ as well as the earlier requirements. Take the maximum of each profile with $s_k(u)=2^{-\phi_k(u)}$, where $\phi_k(u)=(B_k u)^{1/k}$. The extra area is at most
$$
\int_0^\infty s_k(u)\,du=\frac{k!}{B_k(\log2)^k}\le k^{-2}.
$$
Both agree on the prescribed interval, since the same floor is added to both. The floor is at most $h_k$ up to $u=1$, since $\phi_k(u)\ge k u$ there. Both still equal $1/2$ at $u=1$ and are strictly smaller immediately afterward.

For mixed products suppose $s_k(v)$ first wins at an argument $v$, so $\phi_k(v)<d_k(v)$, and $v\ge1$. Then $\phi_k(v)<2v$, since $d_k(v)\le v+1$. By concavity, $\phi_k(v+u)-\phi_k(v)\le u\phi_k(v)/(kv)\le u$. This proves $s_k(v+u)\ge s_k(v)h_k(u)$. If $s_k(v)>H_k(v)$, the same bound $\phi_k(v)<2v$ implies $v>(B_k/2^k)^{1/(k-1)}\ge t_k M_k$. Consequently $\phi_k(v)<t_k+v/M_k\le2v/M_k$, and the increment is at most $u/M_k$. Use $H_k(u)\le2^{-u/M_k}$ for this mixed product. The $s_k,s_k$ products follow directly from the subadditivity of $u^{1/k}$. Equality at a crossover is already covered by the winning original profile.

In physical coordinates $s_k=2^{-(\log_2 x)^{1/k}}$ is nondecreasing in $k$ for $x\ge2$. Where it wins, the derivative of the added branch $x s_k$ as a function of $x$ is $s_k(1-\phi'_k(u)/B_k)$, between zero and one by the same increment bound. Thus the cardinalities still have the claimed integer monotonicity, rounding estimate and subadditivity. Both now satisfy the same fixed-$k$ upper estimate of quasipolynomial form with exponent $1/k$. Indeed for $y=\log_2 n/(B_kM_k)$ both original profiles are bounded by $2^{-y}$; $2^{-y}\le2\cdot 2^{-y^{1/k}}$, and the new floor is bounded by $2^{-y^{1/k}}$. Upward rounding gives $R_k(n)\le 3n 2^{-y^{1/k}}$ since $n 2^{-y^{1/k}}\ge1$ for integers $n\ge1$. This strengthening leaves the opposite limiting answers unchanged.

The accompanying exact rational grid check evaluated both exponent inequalities on 449,220 pairs per profile and 120 instances of the active lower-envelope derivative bound for each profile. The proofs above apply at all arguments.

## Sources

[OpenAI, *Quasipolynomial Bounds for Arithmetic Progressions*, September 2026, abstract and section 1.4](https://mathcommunity.github.io/oai-math-revised/papers/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf) · [Community mirror and statement of scope](https://mathcommunity.github.io/oai-math-revised/papers/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/) · [Erdős Problems 169](https://www.erdosproblems.com/169) · [Zach Hunter, *Lower bounds for multicolor van der Waerden numbers*](https://doi.org/10.1007/s11856-025-2735-0).
