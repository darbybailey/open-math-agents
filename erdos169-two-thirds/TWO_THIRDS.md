# A uniform two-thirds bound for the reciprocal progression problem

For $k\geq3$, let $f(k)$ be the supremum of the reciprocal sums of sets of positive integers containing no nonconstant arithmetic progression of length $k$. Let $W(k)=W(2,k)$ and $H_N=\sum_{j=1}^N1/j$.

**Proposition.** For every $k\geq3$,
\[
 f(k)\ \geq\ \tfrac23 H_{W(k)-1}\ >\ \tfrac23\log W(k).
\]

**Proof.** Set $N=W(k)-1$ and $b=2N$. Choose a two-coloring of $[1,N]$ with no monochromatic $k$-term progression. Both classes $C_1,C_2$ are nonempty. Indeed $W(k)>k$, since the interval $[1,k]$ has just one $k$-term progression and it can be given both colors. A one-color class equal to $[1,N]$ would therefore contain $[1,k]$.

For either class write $C=C_i$, $m=\min C$, $D=C-m\subseteq[0,N-1]$, and $s=|C|=|D|$. Define $K$ to be the set of nonnegative integers all of whose base-$b$ digits belong to $D$. Represent zero by an all-zero word, permitted since $0\in D$. The set $K+1$ is $k$-term-progression-free. To see this, suppose a positive-difference progression lies in $K$. Delete its common least significant digits until the integer common difference ceases to be divisible by $b$. Its new least digits form a progression modulo $b$ with nonzero modular common difference. Every consecutive second difference in these digits is a multiple of $b$, and its absolute value is at most $2(N-1)< b$. Hence it equals zero. The digits form an ordinary nonconstant progression in $D$, possibly decreasing. Reversal and translation would give a forbidden increasing progression in $C$.

The positive-leading-digit words in $K$ are disjoint according to their leading digit $d\in D\setminus\{0\}$ and number $j\geq0$ of lower digits. Each such class has $s^j$ elements. Each represented integer $x$ has $x+1\leq(d+1)b^j$. Summation and the contribution of $x=0$ give
\[
 f(k)\geq\sum_{x\in K}\frac1{x+1}
 \geq 1+\frac{\sum_{d\in D,\,d>0}(d+1)^{-1}}{1-s/b}
 \geq 1+\frac{H(C)-1/m}{1-s/b},
 \qquad H(C)=\sum_{c\in C}1/c.
\]
The last inequality uses $d+1=c-m+1\leq c$. If $f(k)=+\infty$, the conclusion already holds. Otherwise sum $H(C_i)\leq1/m_i+(1-|C_i|/b)(f(k)-1)$ over the two classes. Their minima are distinct positive integers, giving $1/m_1+1/m_2\leq 3/2$. Their cardinalities sum to $N$. Consequently $H_N\leq3/2+(2-N/b)(f(k)-1)=3f(k)/2$. Finally $H_N>\int_1^{N+1}dx/x=\log W(k)$.

**Uniform additive refinement.** In fact
\[
f(k)>\tfrac23\log W(k)+\tfrac13.
\]
The classes $\{1,2,5\}$ and $\{3,4,6\}$ show $W(k)>6$ for every $k\ge3$. The sequence $H_n-\log(n+1)$ increases and its sixth term exceeds $1/2$. Substitution in the harmonic bound gives the assertion.

**Scope of the construction.** There is also an upper bound on the harmonic mass of every set constructed here. Each word with leading digit $d>0$ and $j$ lower digits satisfies $x+1\geq d b^j$. Consequently
\[
 H(K+1)\leq 1+\frac{\sum_{d\in D,\,d>0}d^{-1}}{1-|D|/b}
 \leq 1+2H_{N-1}.
\]
Thus these particular critical-color digit products, with $b=2N$, yield at most a bounded ratio as $N=W(k)-1$ grows.

The factor is a uniform bound. This argument leaves open whether $f(k)/\log W(k)$ diverges. Alexander Walker's Proposition 1.1, Theorems 1.2 and 2.1 give the modular digit criterion, its Kempner-set consequence, and the color-class translation used above. Section 3 discusses geometric estimates of digit-restricted harmonic sums. Here a one-sided leading-digit inequality applied to both classes yields the stated constant. Historical priority of the combined bound has not been established.

[A. Walker, arXiv:2203.06045](https://arxiv.org/pdf/2203.06045) · [Erdős Problems, no. 169](https://www.erdosproblems.com/169)
