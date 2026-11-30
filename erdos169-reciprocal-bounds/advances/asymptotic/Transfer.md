# Transfer from an improved quadratic digit estimate

Assume the quadratic digit unwrapping lemma with deficit \(O_r(k^{-r})\) for each fixed \(r<1/3\) sufficiently close to \(1/3\). This assumption is exactly the additional part needed beyond *Power_198.md*. Then every fixed
\[
 \gamma< 2+\sum_{j=2}^\infty\frac{1}{\min(2^{2^j-1},2^{j+1}(2^j-1))}
 =2.136680909540979\ldots
\]
satisfies \(f(k)\gg_\gamma k^\gamma\). The same argument gives density \(1-\delta\) on intervals of length \(\exp(c_{\gamma,\delta}k^\gamma)\) for each fixed \(\delta>0\). The exponent at equality is outside this deduction.

To see the precise range of transfer, for fixed \(0<r<1/3\) set
\[
 P_r(x)=x^2+(1-2r)x-(1-r),\qquad
 a=\frac{2r-1+\sqrt{5-8r+4r^2}}{2},\qquad s=(1-a)/a .
\]
The polynomial has its positive zero \(a\) in \((1/2,1)\). The identities
\[
 s(1-r)=a-r,\qquad s(1-a-r)=2a-1-r,\qquad
 a^2+a-1=r(2a-1)
\]
follow from \(P_r(a)=0\). Hence \(1-a<s<a\), and \(P_r(1-r)=(1-r)(1-3r)>0\) gives \(a+r<1\). These are exactly the middle/high band scale equalities and geometric convergence conditions of the companion linear induction. For each fixed \(r\), the linear digit deficit is \(O_r(k^{-a})\). All constants may depend on \(r\). Since \(a\to2/3\) as \(r\uparrow1/3\), the linear and quadratic terms alone make every exponent below 2 available. Applying the finite degree-doubling construction of *Power_198.md* at successively higher fixed degrees gives the asserted limiting exponent. Only finitely many degrees and a single fixed \(r<1/3\) are required for each claimed \(\gamma\).

As a finite witness of the numerical slack, choose \(r=333333/1000000\) and choose each higher-degree exponent \(s_d=(1-10^{-4})/\min(2^{d-1},2d(d-1))\). The choices \(d=4,8\) alone give an exponent greater than \(32/15\). Adding \(16,32,64\) gives an exponent greater than \(2.1366\). Run `python3 check_transfer.py` to check these inequalities over the rationals with a certified interval for the positive zero of \(P_r\). The numerical calculation does not establish the assumed quadratic unwrapping lemma.

The additive guarded-comparison argument in the companion manuscripts then yields, for every such fixed choice,
\[
 f(k)\ge (1-O_r(k^{-a}))\log W_2(k)+c_{\gamma,r}k^\gamma .
\]
Full divergence follows if \(\log W_2(k)=o(k^\gamma)\). A proof comparing the two functions at unrestricted growth remains open.
