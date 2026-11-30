# Hereditary uniformity at the local-lemma scale for van der Waerden colorings

Write \(W_2(k)\) for the two-color van der Waerden number. A previous project note shows that if \(f(k)/\log W_2(k)\to1\) along a sequence, every critical sign coloring of \([W_2(k)-1]\) must have small fixed-order interval Gowers norms on all subprogressions of polynomial length. The following existence result tests the converse strategy of deducing a persistent spectral bias from progression avoidance and interval length alone.

**Theorem.** For sufficiently large \(k\), set
\[
N=\left\lfloor(1-2k^{-1/2})\frac{2^{k-1}}{ek}\right\rfloor.
\]
There are at least \(2^N\exp(-(1+o(1))N/(2k^2))\) sign words on \([N]\) that avoid every nonconstant monochromatic \(k\)-term arithmetic progression and satisfy the following bounds simultaneously for every ordinary subprogression \(P\) of length \(m\). Reindex its signs in increasing order as \(g:[m]\to\{-1,1\}\). Then
\[
 |\mathbb E_{[m]}g|\le\sqrt{12k/m+8/k}.
\]
For \(1\le d\le k\), define \(T_d(g)\) as the average of the product of the \(2^d\) vertex signs over all ordered integer cubes \((x,h_1,\ldots,h_d)\) whose vertices \(x+\omega\cdot h\) belong to \([m]\). Repetitions and negative increments are included. With \(A_d=4^d2^{d-1}(4d)^{d+1}\) and \(B_d=2\,4^d(4d)^{d+1}\),
\[
 0\le T_d(g)\le A_d/m+B_d\sqrt{3k/m+2/k}.
\]
Here \(T_d(g)^{1/2^d}=\|g\|_{U^d}/\|1_{[m]}\|_{U^d}\) under zero extension outside the interval. In particular, the relative norm tends to zero for each fixed order, uniformly on all \(P\) with \(|P|\ge L(k)\) whenever \(L(k)/k\to\infty\). On subprogressions of length at least \(k^2\), the relative norm tends to zero uniformly even for \(1\le d\le (1-\varepsilon)\log_2\log k\), for each fixed \(0<\varepsilon<1\). Indeed \(\log(A_d+B_d)=O(d\log(2d))\) and \(2^d\le(\log k)^{1-\varepsilon}\).

## Proof

Take independent fair signs on \([N]\). For a fixed progression \(P\), Hoeffding's inequality bounds violation of the sign-mean estimate by \(2e^{-6k-4m/k}\).

For the cube estimate take \(m\ge4d\). At least \((m/(4d))^{d+1}\) cubes fit. One can take \(1\le x\le\lfloor m/2\rfloor\) and \(0\le h_j\le\lfloor m/(4d)\rfloor\). A cube has mean-zero product unless every sign occurs an even number of times, which requires coincident corners. For a given distinct pair of corners the equality of their indices determines one increment from the others, with at most \(m(2m)^{d-1}\) choices for the base and remaining increments. The union bound on at most \(4^d\) pairs gives \(\mathbb E[T_d]\le A_d/m\). A given site belongs to at most \((4m)^d\) cubes, by choosing one vertex and the increments. Changing its sign therefore changes the normalized cube sum by at most \(B_d/m\). Bounded differences yields
\[
  \mathbb P\{T_d>A_d/m+B_d\sqrt{3k/m+2/k}\}\le e^{-6k-4m/k}.
\]
For \(m<4d\) the bound already exceeds one. Nonnegativity is the standard cube identity, obtained by pairing the terms of the final difference as a square of a sum over base indices for each fixed choice of the other increments.

Use the variable-dependency asymmetric Lovász local lemma. For every monochromatic \(k\)-AP event \(A\) use the weight \(x_A=e\,2^{1-k}\). For each mean or cube bad event \(B\) on \(m\) sites use \(x_B=e^{-4k-m/k}\). A given site belongs to at most \(k\lfloor(N-1)/(k-1)\rfloor\) increasing \(k\)-APs. Hence a set of \(m\) sites meets \(A\)-events of total weight at most \(\gamma_k m/k\), where
\[
\gamma_k=(1-2/\sqrt{k})k/(k-1)\le1-1/\sqrt{k}.
\]
There are at most \((k+1)N^3\) tests \(B\), counting singletons once. Their combined weights satisfy \(S_k\le(k+1)N^3e^{-4k}=o(k^{-1/2})\). Put \(x_{\max}=\max(x_A,\max_B x_B)=o(k^{-1/2})\). The product of \((1-x_j)\) over the neighbors of any event on \(m\) sites is at least
\[
\exp\bigl(-(\gamma_k m/k+S_k)/(1-x_{\max})\bigr),
\]
since \(\log(1-x)\ge -x/(1-x)\). At \(m=k\) this is at least \(e^{-1}\) for large \(k\), as required for \(A\). For all \(m\) it is at least \(e^{-2m/k-1}\) for large \(k\). Thus \(x_B\) times this product is at least \(e^{-4k-3m/k-1}\), which exceeds \(2e^{-6k-4m/k}\). All hypotheses of the local lemma hold. The probability of simultaneous avoidance is at least \(\prod_j(1-x_j)\).

Finally there are at most \(N^2/(2(k-1))\) increasing \(k\)-APs, by summing \(N-(k-1)d\) over admissible positive differences and bounding by the integral from zero. Their total assigned weight is at most \((1-2/\sqrt k)N/(2k(k-1))\). The logarithm inequality and \(S_k=o(1)\) give the advertised counting bound. Multiplying the joint-avoidance probability by \(2^N\) counts sign words.

## A longer range from the site-degree profile

The same conclusions on discrepancy and cube norms hold at the larger length
\[
 N'=\left\lfloor(1-2/\sqrt{k})\frac{2^{k-1}}{e k\log 2}\right\rfloor.
\]
There are at least \(2^{N'}\exp(-(1+o(1))N'/(2k^2\log 2))\) such words. To see this, write \(K=k-1\), \(z=(v-1)/(N'-1)\) for a fixed site \(v\), and \(s=j/K\) for the site offset in a progression. For this offset there are at most \(((N'-1)/K)g_z(s)\) positive integer steps, where
\[
g_z(s)=\min\{z/s,(1-z)/(1-s)\}.
\]
At endpoints use the remaining constraint in place of the expression with zero denominator. The function is increasing up to \(z\) and decreasing thereafter, with maximum at most one. Its integral over \([0,1]\) is the binary entropy \(-z\log z-(1-z)\log(1-z)\le\log 2\), interpreting \(0\log0=0\). The endpoint sum is bounded by \(K\int_0^1g_z(s)\,ds+2\). Indeed, on each monotone side charge each sampled value to the adjacent mesh interval towards the mode, omitting the two samples nearest the mode. This proves the site degree bound
\[
 D(v)\le(N'-1)\left(\log2+2/(k-1)\right).
\]
In the local-lemma proof replace \(\gamma_k\) by \((1-2/\sqrt k)(1+2/((k-1)\log2))\), which is at most \(1-1/\sqrt{k}\) eventually. The total number of ordinary \(k\)-APs remains at most \((N')^2/(2(k-1))\), giving the displayed count.

There is a further factor of two if one uses the lopsided local lemma. In particular, define
\[
 N''=\left\lfloor(1-2/\sqrt{k})\frac{2^k}{e k\log 2}\right\rfloor .
\]
All the same local uniformity bounds hold for at least \(2^{N''}\exp(-(1+o(1))N''/(k^2\log2))\) avoiding words at this length.

For each progression take two separate bad events, all-plus and all-minus, of probability \(2^{-k}\) and assign each weight \(e2^{-k}\). Join overlapping monochromatic events only when their prescribed signs differ. Keep every edge from a cube or mean test to any event of intersecting support. To verify the lopsided condition for an all-plus event \(A\), change every sign on its support to plus. This couples the original law to its law conditioned on \(A\). It preserves disjoint events and can only create additional occurrences of overlapping same-plus events. For any subfamily of nonneighbors, their joint nonoccurrence therefore has probability under conditioning on \(A\) at most its original probability. Bayes gives the required bound on \(\mathbb P(A\mid\text{no selected nonneighbors})\). The all-minus case follows by sign symmetry. All nonneighbors of a cube or mean test have disjoint support from that test.

At \(N''\) the total weight of opposite-sign events neighboring one monochromatic event is at most \(\gamma_k\), using the improved \(\gamma_k\) above. For a uniformity test on \(m\) sites count both signs, giving at most \(2\gamma_k m/k\). Since \(\gamma_k\le1-1/\sqrt{k}\) and \(x_{\max}=o(k^{-1/2})\), the neighbor products of the first and second types are again bounded below by \(e^{-1}\) and \(e^{-2m/k-1}\), respectively. The asymmetric lopsided local lemma gives the same product estimate for joint avoidance: by the usual induction, conditioning any one event on the nonoccurrence of any selected others bounds its probability by its own weight. This follows by splitting conditioning events into neighbors and nonneighbors, using the lopsided condition on the numerator and the induction hypothesis on the denominator. There are now twice as many single-color bad events; summing their weights gives the displayed counting bound.

## Consequence for Problem 169

At this particular exponential length even high-entropy populations of avoiding colorings can have negligible bias and negligible local Gowers norms. A uniform positive defect on an interval of length at least \(N^\sigma\), deduced solely from avoidance at these lengths, is impossible for every fixed \(\sigma>0\). The remaining possible source of a defect in the previous criterion is additional information about *critical* colorings at \(N=W_2(k)-1\), or a quantitative threshold above the local-lemma scale. The construction rules out a universal bias for *every* avoiding word at these lengths. Existence of a specially chosen biased word at a critical length would still suffice for the earlier ratio criterion. This argument supplies no improved bound on the unrestricted ratio and makes no priority claim for the local-lemma construction.

The length qualification also matters at the short end. Every critical coloring contains a monochromatic progression of length \(k-1\). Indeed, adjoining a final sign to an avoiding \((k-1)\)-word on \([W_2(k-1)-1]\) yields a \(k\)-avoider on \([W_2(k-1)]\), since the first \(k-1\) elements of any candidate \(k\)-AP lie in the original interval. Thus \(W_2(k)-1\ge W_2(k-1)\). The defining property of \(W_2(k-1)\) supplies the short monochromatic progression in any critical word.

## Reproducible finite controls

`python3 verify_example.py` prints `control.json`. The word generator is specified by SHAKE-256 with a public seed. Two independent counts, using shifted bitsets and literal position tests, verify zero monochromatic \(k\)-term progressions. The script also performs a direct low-dimensional cube enumeration on short words to check the much faster global norm calculation. The exact ratios below are normalized cube averages, before taking the fourth or eighth root.

| \(k\) | \(N\) | monochromatic \(k\)-APs | \(T_2\) | \(T_3\) |
|---:|---:|---:|---:|---:|
| 16 | 512 | 0 | 65829/11184832 | 16752241/1431666688 |
| 19 | 4096 | 0 | 2070339/2863311616 | 1073686317/733007839232 |

For the 4096-site word, the largest absolute sign sum over its 14372 length-512 progressions is 58. These two finite words were selected independently of the asymptotic theorem and do not establish behavior at \(W_2(k)-1\).

The asymmetric local lemma, including the probability lower bound, is stated in [Moser and Tardos, Theorem 1.1](https://arxiv.org/pdf/0903.0544). The bounded-differences estimate is [McDiarmid's inequality, Theorem 5.3.4 in Aspnes's notes](https://www.cs.yale.edu/homes/aspnes/classes/469/notes.pdf).
