# Higher harmonics of a critical coloring

Let $N=W_2(k)-1$, let $c:[N]\to\{-1,1\}$ have no monochromatic nonconstant $k$-term arithmetic progression, and put $R_k=f(k)/\log W_2(k)$. Write $e(x)=\exp(2\pi i x)$. For a frequency $\alpha$ put

$$
C_j=N^{-1}\sum_{n=1}^N c(n)e(j\alpha n),\qquad L=|C_1|,\qquad T=|C_3|.
$$

The frequency can be chosen separately for every coloring and need not maximize $L$. All assertions below include frequency zero.

**Two-frequency inequality.** Uniformly as $k\to\infty$,

$$
R_k\ \ge\ 1+\max\left\{\frac{\pi L}{4},
                   \frac{9\pi}{32}\left(L-\frac T3\right)\right\}-o(1).
\tag{1}
$$

The second term improves the first when $T<L/3$. A sequence with $\liminf(L-T/3)\ge16/(15\pi)\approx0.33953$ forces $\liminf R_k\ge2$. When all higher odd harmonics tend to zero along a sequence, the stronger bound $\liminf R_k\ge 1+\liminf L$ holds. These conclusions quantify the effect of observed Fourier information. They do not assert that any family of critical colorings has a persistent nonzero Fourier peak.

**Rigidity at equality.** Suppose $L\to\ell>0$ and $R_k\to 1+\pi\ell/4$. Write $C_1=Le^{i\theta}$. For every fixed integer $j\ge1$,

$$
e^{-ij\theta}C_j\longrightarrow
\ell\,\frac{\sin(\pi j/2)}{j},\qquad C_0\longrightarrow0.
\tag{2}
$$

For example, the third harmonic must have modulus $\ell/3$ with opposite phase after alignment. The even harmonics must vanish. The assumptions also force $\ell\le 2(\sqrt2-1)/\pi$.

## Progressions with almost constant phase

The arithmetic input is the project's earlier transfer. If an ordinary progression of length $N^{s-o(1)}$ has absolute mean sign $b-o(1)$, then

$$
\liminf R_k\ \ge\ \max\{1+sb,\;s(1+b)/(1-b)\}.
\tag{3}
$$

At $b=1$ the second conclusion follows by taking $b$ up to one from below. The input applies to any progression inside the critical interval, using its integer time coordinate. [Project transfer, section 1](https://github.com/darbybailey/open-math-agents/blob/8be3c7aee4c8d2ca4f6a26b2488f991016a7c6ec/erdos169-reciprocal-bounds/advances/asymptotic/Spectral_rigidity.md)

We may pass to a subsequence where $R_k,L,T$ have limits and the probability measures $\mu_N=N^{-1}\sum_n\delta_{x_n}$ and signed measures $\nu_N=N^{-1}\sum_n c(n)\delta_{x_n}$ converge weakly, with $x_n=\alpha n-\theta/(2\pi)\bmod 1$. When $L=0$ any orientation will do. Write the limits as $\mu,\nu$. For every continuous test $\varphi$ we have $|\int\varphi\,d\nu|\le\int|\varphi|\,d\mu$, hence $\nu=h\mu$ for a real $h$ with $|h|\le1$. Let $B=\|h\|_{L^\infty(\mu)}$.

If $\mu$ is uniform, Dirichlet approximation gives $1\le d\le D=\lfloor\sqrt N\rfloor$ with $\|d\alpha\|\le1/D$. Split each residue class modulo $d$ into consecutive runs of $H=\lfloor D/\log N\rfloor$ terms. The discarded fraction is $O(1/\log N)$, and the phase diameter of each run tends to zero. Let $B_N$ be the largest absolute mean sign of the runs. For any fixed continuous test, replacing it by its initial value on each run gives

$$
\left|\int\varphi\,d\nu_N\right|
\le B_N\int|\varphi|\,d\mu_N+o_\varphi(1).
$$

It follows that $\liminf B_N\ge B$. Indeed, on any subsequence attaining the lower limit the integral inequality passes to the limit for every continuous test. By the characterization of domination of signed measures this bounds $|h|$ almost everywhere by that lower limit. Equation (3) applied to the best run gives

$$
\liminf R_k\ \ge\ \max\{1+B/2,\;(1+B)/(2(1-B))\}. \tag{4}
$$

If $\mu$ is nonuniform, it has a nonzero Fourier coefficient at some fixed integer $a>0$. The absolute value of $N^{-1}\sum e(a\alpha n)$ stays bounded away from zero, since translating the phase changes only its argument. The geometric-series estimate gives $\|a\alpha\|=O(1/N)$. Partition residues modulo $a$ into runs of $\lfloor N/\log N\rfloor$ terms. The same comparison gives runs of length $N^{1-o(1)}$ with bias at least $B-o(1)$, whence

$$
\liminf R_k\ \ge\ (1+B)/(1-B),\qquad B\ge\ell. \tag{5}
$$

The last inequality uses $\ell=|\int e(x)h(x)\,d\mu(x)|$. Equations (4) and (5) also hold when the denominators vanish, in the extended-real sense.

## The third harmonic and the higher odd harmonics

In the uniform case let $u=2\pi x$. Alignment gives $\int h(x)\cos u\,dx=\ell$. Since $\int|\cos u|\,dx=2/\pi$, we have $B\ge\pi\ell/2$. Testing instead against $\cos u+\cos(3u)/3=(4/3)\cos^3u$ gives

$$
\ell-\tfrac13\lim T
\ \le\ \int h(x)[\cos u+\tfrac13\cos(3u)]\,dx
\ \le\ \frac{16}{9\pi} B .
$$

Here all integrals use uniform probability on one period. Insert the two bounds on $B$ in (4). In (5), $\liminf R_k\ge1+\ell$ already dominates both terms, since $9\pi/32<1$. The subsequence argument proves the uniform error in (1). If $\liminf(L-T/3)\ge16/(15\pi)$, the cubic test gives $B\ge3/5$ in the uniform case, sufficient for a factor of two in (4). In the nonuniform case $B\ge\ell\ge16/(15\pi)>1/3$ gives the result by (5).

Suppose now that $C_j\to0$ for every fixed odd $j\ge3$. In the uniform case the real function $[h(x)-h(x+1/2)]/2$ has Fourier coefficients zero everywhere except at $\pm1$, with aligned coefficients $\ell$ at both. Uniqueness of Fourier coefficients in $L^2$ identifies this function as $2\ell\cos(2\pi x)$ almost everywhere. Its absolute value is at most $B$, so $B\ge2\ell$. Equation (4) now gives $\liminf R_k\ge1+\ell$. Equation (5) gives at least that much in the nonuniform case. Taking subsequences covers varying $L$.

## Equality and quantitative stability

Under the assumptions of (2), the nonuniform case is impossible by (5) because $(1+\ell)/(1-\ell)>1+\pi\ell/4$ for $\ell>0$. In the uniform case (4) and $B\ge\pi\ell/2$ force $B=\pi\ell/2$. Equality in $\int h\cos u\le B\int|\cos u|$ then requires $h=B\,\mathrm{sgn}(\cos u)$ almost everywhere. Its Fourier coefficients are $2B\sin(\pi j/2)/(\pi j)$ for $j\ne0$, and its mean is zero. This proves (2). The second part of (4) additionally gives $(1+B)/(2(1-B))\le1+B/2$, equivalently $B\le\sqrt2-1$.

One can also bound the error in (2). Along a uniform-phase subsequence write $\lim R_k=1+\pi\ell/4+\eta<\infty$ and $\Delta=2B/\pi-\ell$. Then $0\le\Delta\le4\eta/\pi$. The nonnegative function $w=B-\mathrm{sgn}(\cos u)h$ satisfies $\int w|\cos u|=\Delta$ and $w\le2B$. For $0<a\le1$, the set $|\cos u|\le a$ has uniform mass $2\arcsin(a)/\pi\le a$. Hence $\int w\le2Ba+\Delta/a\le2\sqrt{2B\Delta}$ when $a=\sqrt{\Delta/(2B)}$, with the zero cases taken by continuity. Every fixed aligned harmonic accordingly satisfies

$$
\limsup\left|e^{-ij\theta} C_j-\ell\frac{\sin(\pi j/2)}{j}\right|
\ \le\ \sqrt{32\eta/\pi}+4\eta/\pi,\qquad j\ge1.
$$

Indeed the difference between $h$ and $B\,\mathrm{sgn}(\cos u)$ has $L^1$ norm $\int w$, and $B-\pi\ell/2=\pi\Delta/2$. The same bound holds for $|C_0|$. Along a nonuniform subsequence (5) gives the separate explicit lower bound on the excess. These deductions use the project's manuscript transfer and have not been externally refereed. The unrestricted limit in [Erdős #169](https://www.erdosproblems.com/169) remains open.
