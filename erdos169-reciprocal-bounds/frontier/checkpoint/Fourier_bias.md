# Fourier bias of critical two-colorings and Erdős #169

Let $W=W_2(k)$, $N=W-1$, and let $c:[N]\to\{-1,1\}$ be any coloring with no monochromatic nonconstant $k$-term arithmetic progression. Let $f(k)$ be the supremum of reciprocal sums of sets of positive integers avoiding such a progression. Put $e(t)=\exp(2\pi i t)$ and define the Fourier peak and the normalized reciprocal sum by

$$
  L(c)=\max_{\alpha\in\mathbb R/\mathbb Z}
   \left|N^{-1}\sum_{n=1}^{N}c(n)e(\alpha n)\right|,
  \qquad R_k=\frac{f(k)}{\log W}.
$$

The maximum includes frequency zero. The following consequence of the project's existing biased-progression transfer improves its linear Fourier coefficient from $1/2$ to $\pi/4$.

**Proposition.** As $k\to\infty$, uniformly over critical colorings,

$$
                      R_k\ge 1+\frac{\pi}{4}L(c)-o(1).
$$

There is a stronger conclusion for large Fourier peaks. If critical colorings $c_k$ with $\liminf L(c_k)\ge6/(5\pi)$ can be selected along a sequence of $k$, then $\liminf R_k\ge2$ on that sequence. Whether critical colorings attain such a persistent peak is open in this argument.

## The input from the existing construction

Suppose a critical coloring contains a progression with at least $N^{s-o(1)}$ terms and absolute mean sign at least $b-o(1)$, for fixed $s>0$ and $0\le b\le1$. The project's transfer gives

$$
 \liminf R_k\ge \max\left\{1+s b,\ s\frac{1+b}{1-b}\right\}.
 \tag{1}
$$

For $b=1$ the second term means infinity, by applying the result at every smaller fixed bias. On the shorter progression the majority color has density at least $a=(1+b)/2-o(1)$ over a logarithmic length of at least $(s-o(1))\log W$. The full critical interval has a color class of density $p\ge1/2$. Rectification to cyclic alphabets loses $o(1)$ density for either block. Using $j$ full blocks followed by a short or full block gives limiting densities $2^{-j}(1+b)/2$ and $2^{-j-1}$ on consecutive bands of respective normalized lengths $s$ and $1-s$. Integrating the bounds over $j\ge0$ yields $1+sb$. Using short blocks alone gives the geometric sum $sa/(1-a)$ with $a=(1+b)/2$. Formally one first sums finitely many bands with length exponent less than $s$, then passes to the limit. The passage from integrated density to harmonic mass and the rectification input are established in [section 1 of the project's spectral manuscript](https://github.com/darbybailey/open-math-agents/blob/8be3c7aee4c8d2ca4f6a26b2488f991016a7c6ec/erdos169-reciprocal-bounds/advances/asymptotic/Spectral_rigidity.md).

## Proof of the proposition

Fix any sequence with $k\to\infty$ along which $L(c)\to\ell$ and $R_k$ has a limit. Compactness of the possible Fourier peaks allows this extraction from any candidate counterexample. An infinite limit for $R_k$ already gives the inequalities. Choose a maximizing frequency $\alpha_N$, which exists by compactness, and a phase $\theta_N$ making the real part of the aligned sum equal to its modulus. Thus

$$
 L(c)=N^{-1}\sum_n c(n)\cos(2\pi\alpha_N n-\theta_N).
 \tag{2}
$$

By compactness of probability measures on the circle we can arrange that the empirical measures of $\alpha_N n\bmod 1$ converge weakly. There are two cases.

**Uniform limiting phase distribution.** Dirichlet approximation gives $1\le d\le D=\lfloor\sqrt N\rfloor$ with $\|d\alpha_N\|\le1/D$. Split each residue class modulo $d$ into runs of $H=\lfloor D/\log N\rfloor$ consecutive members and discard its final remainder. The discarded fraction is at most $dH/N=o(1)$. The cosine in (2) varies by $O(H/D)=o(1)$ on each retained run. Let $B_N$ be the largest absolute mean sign on these runs. Replacing the cosine by its value at the start of each run in (2), and applying the same oscillation bound to its absolute value, gives

$$
 L(c)\le B_N\,N^{-1}\sum_n |\cos(2\pi\alpha_N n-\theta_N)|+o(1).
 \tag{3}
$$

The average on the right tends to $2/\pi$. Weak convergence gives this for fixed orientation, and compactness of orientations and the Lipschitz property of cosine make the convergence uniform in $\theta_N$. Thus some progression of length $N^{1/2-o(1)}$ has absolute mean sign at least $\pi\ell/2-o(1)$. In this case $\ell\le2/\pi$. Applying (1) with $s=1/2, b=\pi\ell/2$ gives

$$
 \liminf R_k\ge
 \max\!\left\{1+\pi\ell/4,\,
       \frac{1+\pi\ell/2}{2(1-\pi\ell/2)}\right\}.
 \tag{4}
$$

**Nonuniform limiting phase distribution.** Some nonzero Fourier coefficient of the limiting probability measure is nonzero, since trigonometric polynomials are dense in the continuous functions on the circle. For a fixed positive integer $h$ we therefore have

$$
 \left|N^{-1}\sum_{n=1}^N e(h\alpha_N n)\right|\ge c_0>0
$$

eventually. The geometric sum bound implies $\|h\alpha_N\|\le C/N$, including exact integer values. In every residue class modulo $h$, partition the interval into runs of $H'=\lfloor N/\log N\rfloor$ terms. The fraction discarded is $O(h/\log N)=o(1)$. The cosine oscillates by $O(CH'/N)=o(1)$ on each run. Equation (3), now using these runs and the bound $|\cos|\le1$, gives a progression of length $N^{1-o(1)}$ with absolute mean sign at least $\ell-o(1)$. This argument also covers $\alpha_N=0$. Applying (1) with $s=1, b=\ell$ yields

$$
                       \liminf R_k\ge(1+\ell)/(1-\ell).
 \tag{5}
$$

Equations (4) and (5) both imply the stated linear inequality. For the second assertion, $\ell\ge6/(5\pi)$ gives $\pi\ell/2\ge3/5$ in (4), so its second bound is at least two. In (5) it suffices that $\ell\ge1/3$, which follows from $6/(5\pi)>1/3$. The subsequence argument gives both conclusions uniformly in the choice of critical coloring.

These bounds quantify what a measured Fourier peak would imply at growing $k$. They give no positive lower bound on that peak. The unrestricted limit in [Erdős problem #169](https://www.erdosproblems.com/169) remains open. This deduction uses the project's manuscript transfer in (1) and has not been independently refereed.

The [six-term calculation](fourier/Six_term_spectrum.md) determines the maximal Fourier peak over every classified critical word at k=6 and every real frequency.
