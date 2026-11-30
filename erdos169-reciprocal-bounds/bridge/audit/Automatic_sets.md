# Finite improvements to automatic progression-free sets

Fix an integer $k\ge3$. Write $H(A)=\sum_{n\in A}1/n$ for a set of positive integers, $r_k(N)$ for the maximum size of a subset of $[1,N]$ without a nonconstant $k$-term arithmetic progression, and $f(k)$ for the supremum of $H(A)$ over such sets. A set is $b$-automatic if a finite automaton accepts its canonical base-$b$ expansions, most significant digit first and without leading zeros, for a fixed integer $b\ge2$.

**Theorem.** Let $A$ be $k$-progression-free. If $|A\cap[1,N]|=O(N^{1-\delta})$ for some $\delta>0$, then for every sufficiently large $N$ there exists a finite $k$-progression-free set $B\subseteq[1,3N-1]$ with

$$
 B\cap[1,N]=A\cap[1,N],\qquad H(B)>H(A).
$$

Every $k$-progression-free automatic set satisfies the counting hypothesis. Consequently none attains $f(k)$, in any fixed integer base.

## Replacing the tail

Take any $k$-progression-free $C\subseteq[1,N]$ of cardinality $r_k(N)$. Translate either $C$ or its reflection $N+1-C$ into $[2N,3N-1]$ by adding $2N-1$. Either copy can be joined to $A\cap[1,N]$. Indeed an increasing progression crossing the gap has step at least $N$. With $k\ge3$, two consecutive terms must lie in the same interval, where their difference is at most $N-1$. These inequalities are incompatible. For each $c\in C$, the two reflected locations have mean $(5N-1)/2$. The better whole orientation contributes at least $2r_k(N)/(5N-1)$ by convexity of the reciprocal.

Behrend's construction gives $r_k(N)\ge r_3(N)\ge N\exp[-C_0\sqrt{\log N}]$ for an absolute $C_0>0$ and all sufficiently large $N$. The harmonic contribution of the new block therefore exceeds any fixed multiple of $N^{-\delta}$ eventually. Meanwhile summing the count hypothesis over $(2^jN,2^{j+1}N]$ gives $\sum_{n\in A,\,n>N}1/n=O(N^{-\delta})$, taking $0<\delta<1$ smaller if needed. This proves the strict improvement. [Behrend, 1946, original paper](https://doi.org/10.1073/pnas.32.12.331)

In particular, if $A$ attains a finite $f(k)$, every $N\ge1$ satisfies

$$
 \sum_{n\in A,\,n>N}\frac1n\ \ge\ \frac{2r_k(N)}{5N-1}.
$$

Such a maximizer has $\limsup_{N\to\infty}\log(1+|A\cap[1,N]|)/\log N=1$.

## Counting automatic sets

Take a complete deterministic automaton recognizing the canonical representations. A state is *live* if it admits some continuation to acceptance. The nonlive states are closed under every transition. Use only live states reachable after reading a nonzero-leading prefix, and denote their number by $s$. If $s=0$, the language is empty.

From each of these states $q$ there is a word leading to a nonlive state. Otherwise all continuations of $q$ would end in live states. Fix a nonzero-leading prefix with numeric value $v$ that reaches $q$. For each of the reachable live states choose one accepting suffix, possibly empty. For any length $j$, the $b^j$ continuations of length $j$ represent the consecutive integers from $vb^j$ to $(v+1)b^j-1$. Color them by their chosen suffixes, using at most $s$ colors. By van der Waerden's theorem, sufficiently large $j$ gives a nonconstant $k$-term progression of integers all colored by the same word $w$. Appending $w$ applies the same affine map $x\mapsto b^{|w|}x+\mathrm{val}(w)$ to all its terms, with the empty suffix giving the identity. The results form a nonconstant progression in $A$, a contradiction.

A shortest path to a nonlive state has length at most $s$, since its initial live states cannot repeat. Extend it to exactly $s$ digits. Hence from every relevant live state at most $b^s-1$ words of length $s$ can lead to a live state. For words of length $\ell\ge1$, write $\ell-1=st+r$, $0\le r<s$. There are at most

$$
 (b-1)(b^s-1)^t b^r
$$

accepted words of that length. Put $\lambda=(b^s-1)^{1/s}<b$ and choose any $\max(1,\lambda)<\rho<b$. Summing lengths up to $\lfloor\log_b N\rfloor+1$ gives $O(\rho^{\log_b N})=O(N^{1-\delta})$ with $\delta=1-\log_b\rho>0$. Choosing $\rho>1$ also covers $b^s-1=1$.

Walker's Theorem 2.1 shows that shifted $k$-progression-free Kempner sets can approximate any admissible convergent harmonic sum arbitrarily closely. The result here distinguishes approximation by this class from attainment by any one member. It gives no estimate uniform in growing $k$ for the ratio in Erdős 169. Historical priority is unassessed. [Walker, Theorem 2.1](https://arxiv.org/html/2203.06045v2#S2)
