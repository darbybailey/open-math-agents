# Recovering reciprocal mass from interval extremizers

Let \(r_k(n)\) be the largest size of a subset of \([1,n]\) containing no nonconstant arithmetic progression of length \(k\). Let \(J_k=\int_1^\infty r_k(\lfloor x\rfloor)\,dx/x^2\). For \(k\ge256\),
\[
  (1-20/k)J_k\le f(k)\le J_k .
\]
This improves the relative loss in our earlier guarded-interval comparison from order \(k^{-1/2}\) to order \(k^{-1}\). It is a manuscript estimate. The harmonic-sum comparison belongs to the tradition of Gerver's separated intervals. Translating an extremizer and cropping it is the step used here to control the loss.

For the upper bound, integrate the counting function of any admissible set against \(dx/x^2\) and use the definition of \(r_k\).

Use disjoint blocks \([N,2N)\) with \(N=k2^j,\ j\ge0\). Leave the first \(g=\lfloor(2N-2)/(k-1)\rfloor\) integers in each block empty. Within the remainder place part of a translate of a largest admissible set of \([1,M]\), where \(M=kN\). Every such filling is admissible on its block. Any progression with last term in this block has step at most \(g\). To cross into the occupied portion from an earlier block, two successive terms would have to jump at least \(g+1\). Hence the entire union is admissible.

For internal block coordinates \(i\in[1,N]\), average over shifts \(s\in[1-M,N-1]\). For each of the \(r_k(M)\) possible extremizer elements \(a\), exactly one shift gives \(a+s=i\). Each unguarded point is therefore covered with probability \(r_k(M)/(M+N-1)\). Choose a translate attaining at least the average reciprocal weight. The full block's harmonic weight is at least \(\log 2\), and at most \(g/N\le3/k\) is removed by the guard.

For \(N\le x<2N\), divide \([1,\lfloor k^2x\rfloor]\) into intervals of length at most \(M\). Since \(k^2x\ge kM\),
\[
  r_k(\lfloor k^2x\rfloor)/(k^2x)\le (1+1/k)r_k(M)/M .
\]
Thus the total weight of the chosen blocks is at least
\[
 \alpha_k (J_k-3\log k),\qquad
 \alpha_k=(1+1/k)^{-2}\bigl(1-3/(k\log2)\bigr).
\]
Indeed the rescaled blocks cover the integral from \(k^3\) onward, and the omitted integral is at most \(3\log k\). The inequalities apply to finite truncations before taking a limit.

For completeness take a prime \(k/2<p\le k\) by Bertrand's postulate, and let \(v=1-1/p\). In \(\mathbb Z/p^j\mathbb Z\) the numbers omitting digit \(p-1\) in all \(j\) base-\(p\) positions form a cyclically \(k\)-progression-free set of density \(v^j\). At the first base-\(p\) position where the step varies, all \(p\) digits occur. By translating the set and taking a window, \(r_k(n)\ge n v^j\) for \(n\le p^j\). Integrating on the bands \((p^{j-1},p^j]\) gives \(J_k\ge(p-1)\log p-1\), with floor loss at most \(\int_1^\infty x^{-2}dx=1\). For \(k\ge256\), this is at least \(k\log k/4\). One can use \(p-1\ge k/2-1\), \(\log p\ge\log k-\log2\), and \(\log2\le(\log k)/8\). Finally \(3\log k\le 12J_k/k\) and \(\alpha_k\ge1-(2+3/\log2)/k\ge1-7/k\). This gives the claimed constant with room to spare.

The estimate above is the integral comparison used in section E of Golden_bootstrap.md.

Project attribution: Deldor14, [dyadic-defect source](https://github.com/Deldor14/open-math-agents/tree/148c56d7485b6c037692e1a832f8a1edd7dd4aca/research/erdos142-parity), and [Left to Solve's Problem 142 board](https://lefttosolve.com/api/desk/board?problem=Erdos142.erdos_142&since=135890). The crop comparison above is a separate deduction.
