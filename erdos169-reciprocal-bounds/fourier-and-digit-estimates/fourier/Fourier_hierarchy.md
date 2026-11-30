# An exact hierarchy for odd Fourier harmonics

Let $W=W_2(k)$ be the least positive integer for which every two-coloring of $[1,W]$ has a monochromatic nonconstant $k$-term arithmetic progression. Choose a critical sign coloring $c$ on $N=W-1$ sites and any frequency $\alpha$. Write $C_j=N^{-1}\sum_{n=1}^N c(n)e^{2\pi i j\alpha n}$, $L=|C_1|$, and $R_k=f(k)/\log W$. All logarithms are natural.

Suppose $k\to\infty$ along a sequence, and $C_j\to0$ for $j=3,5,\ldots,2m+1$, where $m$ is fixed. The first-harmonic condition $\liminf L\ge(3/5)M_m$ implies
$$
\liminf R_k\ge2 .
$$
Here $M_m$ is the largest possible modulus of the first Fourier coefficient of a real circle profile bounded in absolute value by one, with those higher Fourier coefficients zero, under uniform probability measure. We give its exact value by a finite rational matrix test. The constant $M_m$ is sharp for this profile problem. The threshold for actual critical colorings is sufficient. The occurrence of the harmonic conditions for growing $k$ remains open.

| Odd harmonics tending to zero | Sufficient first-harmonic threshold, rounded upward |
|---|---:|
| None | 0.381971863421 |
| 3 | 0.335900419388 |
| 3, 5 | 0.320469524783 |
| 3, 5, 7 | 0.313291636435 |
| 3 through 15 | 0.304260011295 |
| 3 through 25 | 0.301799626029 |
| Every fixed odd harmonic from 3 onward | 0.3 exactly |

The lower numerical thresholds have progressively stronger hypotheses. The row for the third harmonic recovers the preceding manuscript's zero-third-harmonic result. The last row follows by taking fixed $m$ arbitrarily large.

## The finite matrix

Expand $\tan x=\sum_{j\ge0}t_j x^{2j+1}$. Let $T_m(a)$ be the $(m+1)$ by $(m+1)$ lower triangular matrix whose entry in row $i$, column $j$, numbered from zero, is $t_{i-j}a^{2(i-j)+1}$ for $i\ge j$. Let $a_m$ satisfy $\|T_m(a_m)\|_{2\to2}=1$. Then
$$
M_m=2a_m/\pi .
$$

To see this, rotate the profile so its first coefficient is a nonnegative real $\ell$, average with its reflection, and take its half-turn odd part. These operations preserve $\ell$, the prescribed zeros, and the unit bound. With $u$ in radians and $\widehat h(j)=\int h(u)e^{-iju}\,du/(2\pi)$, the analytic function $F(z)=2\sum_{j\ge1}\widehat h(j)z^j$ has real part equal to the Poisson extension of $h$. It is odd with $F(z)=2\ell z+O(z^{2m+3})$. For a nonconstant profile, $|\operatorname{Re}F|<1$ in the disk by the maximum principle. The constant case after symmetrization is zero.

The map $g=\tan(\pi F/4)$ sends that strip into the unit disk. It is odd and vanishes at zero. Schwarz's lemma gives $g(z)=zG(z^2)$ for an analytic $G$ bounded by one in the disk. The first $m+1$ Taylor coefficients of $G$ are $t_j a^{2j+1}$ with $a=\pi\ell/2$. Conversely, any Schur function $G$ having these coefficients gives $F=(4/\pi)\arctan(zG(z^2))$ on the analytic branch through zero. Its real part is bounded by one and is the Poisson integral of a real $L^\infty$ boundary profile with the prescribed Fourier data. Hence the classical Carathéodory–Fejér coefficient interpolation theorem makes feasibility equivalent to $T_m(a)$ being a contraction. [Helton and Putinar, §2.5](https://mathweb.ucsd.edu/~helton/BILLSPAPERSscanned/HP07.pdf)

If $J$ reverses the rows, $JT_m(a)$ is real symmetric and entrywise nonnegative. Its largest eigenvalue equals its spectral radius and the norm of $T_m(a)$. All nonzero entries increase with $a>0$ and, for $b>a$, $JT_m(b)\ge (b/a)JT_m(a)$ entrywise. This proves strict monotonicity. The norm starts at zero and is at least one at $a=1$. It crosses one exactly once. For $m=2$, the determinant equation at that crossing reduces to
$$
a^6-6a^5+45a^3-45a^2-45a+45=0 .
$$
For exact root selection the norm test remains authoritative.

As $m$ increases the feasible profiles form nested, weak-star compact subsets of the $L^\infty$ unit ball, with aligned first coefficient and the two symmetries above. Fourier coefficients are weak-star continuous. The decreasing maxima therefore converge to the maximum on their intersection. In the intersection the only possible profiles up to null sets are $2\ell\cos u$, by uniqueness of Fourier coefficients, and their maximum $\ell$ is $1/2$. Thus $M_m\downarrow1/2$.

There is also an elementary rate. For $n=2m+3$ one has
$$
\frac{n^2}{2(n^2-1)}\le M_m\le\frac{1}{2\cos(\pi/(n+1))}.
$$
For the lower bound use $(\cos u-n^{-2}\cos(nu))/(1-n^{-2})$. Its derivative is nonpositive on $[0,\pi]$ since $|\sin(nu)|\le n\sin u$, and its endpoint values are $1$ and $-1$. For the upper bound put $v_j=\sin((j+1)\pi/(n+1))$, $0\le j<n$. The nonnegative polynomial $|\sum_j v_j e^{iju}|^2/\sum_j v_j^2$ has mean one and first coefficient $\sum_{j=0}^{n-2}v_jv_{j+1}/\sum_j v_j^2=\cos(\pi/(n+1))$ by the sine recurrence. Its degree is $n-1$, and all other overlapping coefficients of the symmetrized profile vanish. Their integral pairing is $2\ell\cos(\pi/(n+1))\le1$. Thus the finite profile thresholds approach their limit with excess of order $m^{-2}$.

The leading constant can also be obtained from the matrix characterization:
$$
\lim_{m\to\infty}m^2(M_m-1/2)=\pi^2/16 .
$$
Write $D=m+1$, $p_j=t_j a_m^{2j+1}$, and $S=\sum_{j\ge0}p_j=\tan a_m$. Let $x$ be a unit vector attaining $\|T_m(a_m)\|=1$ and extend it by zero outside its $D$ entries. Truncating the convolution $p*x$ to its first $D$ output entries gives $T_m x$. For the shift $\tau_r$ on $\ell^2(\mathbb Z)$ and $b_r=\sum_{j\ge0}p_j p_{j+r}$, expansion of the squared norm gives
$$
S^2-1\ \ge\ S^2-\|p*x\|_2^2
=\sum_{r\ge1} b_r\|x-\tau_r x\|_2^2 .
$$
Each residue class modulo $r$ meets the support interval in at most $\lceil D/r\rceil$ sites. On a chain of $q$ sites with zero endpoints outside, the smallest eigenvalue of the tridiagonal Dirichlet matrix with diagonal $2$ and off-diagonals $-1$ is $4\sin^2(\pi/(2(q+1)))$, by its sine eigenvectors. Consequently $\|x-\tau_r x\|_2^2\ge4\sin^2(\pi/(2(\lceil D/r\rceil+1)))$. For each fixed $r$, $D^2$ times this lower bound tends to $\pi^2r^2$.

Now $a_m\to a_0^*=\pi/4$. For fixed $r$ the sums defining $b_r$ converge to $b_r^*$ at $a_0^*$ by dominated convergence (all $a_m\le1<\pi/2$). The corresponding $p_j^*$ sum to one. Retaining finitely many nonnegative terms and then taking their number to infinity yields
$$
\liminf D^2(\tan^2 a_m-1)\ \ge\ \pi^2\sum_{r\ge1} b_r^* r^2
= \pi^2\operatorname{Var}(J_*),
$$
where $\Pr(J_*=j)=p_j^*$. The last identity follows by taking two independent copies and expanding their squared difference. Under the weights $t_j a^{2j+1}/\tan a$, the variance of $2j+1$ equals $(a\,d/da)^2\log\tan a$. Since $(a\,d/da)\log\tan a=2a/\sin(2a)$, this variance is $\pi/2$ at $a_0^*$. Hence $\operatorname{Var}(J_*)=\pi/8$. The derivative of $\tan^2 a$ at $a_0^*$ is four, which gives the lower limit $\pi^2/16$ for $m^2(M_m-1/2)$. Expanding the preceding cosine upper bound gives the same upper limit. In particular, the factor-two threshold equals $3/10+3\pi^2/(80m^2)+o(m^{-2})$. This limit describes the interpolation constants as the number of suppressed harmonics grows.

## Arithmetic implication in both phase regimes

Pass to subsequences where $L\to\ell$, $R_k$ has an extended limit, and the empirical phases and signed phases converge after rotating to align the first harmonic. Write the limit signed measure as $h\mu$, where $\mu$ is the limiting phase distribution, and $B=\|h\|_{L^\infty(\mu)}$. The [preceding phase-profile and biased-progression transfer](https://github.com/darbybailey/open-math-agents/blob/b701e22f85d8362adca71606580d5aa6c58b7b06/erdos169-reciprocal-bounds/frontier/analysis/Harmonic_profile.md) gives
$$
\liminf R_k\ge \frac{1+B}{2(1-B)}\quad(\mu\text{ uniform}),\qquad
\liminf R_k\ge \frac{1+B}{1-B}\quad(\mu\text{ nonuniform}).
$$
For $B=1$ the corresponding lower bound is infinite. When $\mu$ is uniform the matrix theorem gives $\ell\le M_m B$. Therefore $\ell\ge3M_m/5$ gives $B\ge3/5$ and the first transfer gives two.

For $m\ge1$ the third coefficient vanishes in the limit. Under any phase distribution test against $p(u)=\cos u-\cos(3u)/6$. Writing $x=\cos u$ gives $p=3x/2-2x^3/3$, of supremum norm $\sqrt3/2$ by differentiation on $[-1,1]$. Thus $\ell=\int hp\,d\mu\le (\sqrt3/2)B$. Since $M_m\ge1/2$, the threshold gives $B\ge\sqrt3/5>1/3$, enough for the nonuniform transfer. For $m=0$, $M_0=2/\pi$ and the original test $B\ge\ell\ge6/(5\pi)>1/3$ suffices. When every fixed odd harmonic from 3 onward tends to zero, apply the profile bounds $B\ge\ell/M_m$ for each fixed $m$ on the same uniform-phase subsequence and take the limit. This last step includes the endpoint $\ell=0.3$.

A stronger condition gives divergence itself along a sequence. Suppose the empirical phases become uniform, every fixed higher odd harmonic tends to zero, and $\liminf L\ge 1/2$. The profile inequality gives $B\ge2\ell\ge1$ on every convergent subsequence. The displayed transfer, applied first at any bias below one and then in the limit, forces $R_k\to\infty$ there. The availability of this spectral behavior at critical lengths is a separate mathematical hypothesis.

## Reproduction and antecedents

Run `python3 check_hierarchy.py` for directed rational enclosures. The checker evaluates the tangent coefficients from the differential equation, locates each matrix threshold using fraction-free leading minors of $I-JT_m$, and bounds $\pi$ by alternating series in Machin's formula. The separate `check_switches.py` checks the third-and-fifth case by a real two-switch calculation. The numerical checks establish constants in the analytic implication. They do not supply a sequence of critical colorings with the proposed spectra.

Prescribed Fourier coefficients of bounded real functions and strip-to-disk interpolation are classical. See [Ghizzetti (1950)](https://www.numdam.org/item/ASNSP_1950_3_4_1-2_131_0/), [Courtney (2010)](https://nyjm.albany.edu/j/2010/16-11v.pdf), and the minimum-norm formulation of [Courtney and Sarason (2012)](https://doi.org/10.7146/math.scand.a-15198). The two-angle waveform that eliminates the third and fifth harmonics also occurs in [Jayne (1976)](https://pure.southwales.ac.uk/en/studentTheses/the-application-of-communication-principles-to-pulse-width-modula/). The calculation here specializes this interpolation to consecutive odd harmonics and applies both phase regimes to the project's Erdős 169 criterion.
