# A finite construction above the base-five greedy reciprocal sum

Let \(f(5)\) be the supremum of reciprocal sums of sets of positive integers avoiding nonconstant five-term arithmetic progressions. The finite construction below gives

\[
f(5)>7.87230515201912672763396140683380.
\]

It exceeds the reciprocal sum of the entire classical greedy set by more than \(0.00000026842814074932565158137172193584\) using only this certificate. An independent tighter enclosure of the greedy sum can strengthen that comparison. This is a constructive lower bound. The extremal value and the large-k question in Erdős Problem 169 remain open.

## The arithmetic construction

Let \(G=1+\{n\ge0:\text{all base-five digits of }n\text{ are }0,1,2,3\}\). It avoids 5-APs: the first digit on which the common difference is nonzero modulo five takes every possible digit across a progression. Start with the members of \(G\) whose \(n-1\) has at most 76 digits, allowing leading zeros. Their largest member is \(U=1+3(5^{76}-1)/4\).

Each of 100 stages supplies positive integers \(m,d\), a list of odd modulus factors and a band specification. Write \(B=4m+1\) and let \(z\) range over \(\{-m,\ldots,m\}^d\). Encode it as \(e(z)=\sum_{i=0}^{d-1}(z_i+m)B^i\), spanning the integer interval \([0,w]\) with \(w=(B^d-1)/2\). Its midpoint satisfies \(e(-z)=w-e(z)\).

The allowed radius residues form a set \(S\) modulo \(M\), constructed in mixed radix. For each modulus factor \(m_i\) use its supplied digit alphabet \(A_i\subseteq\mathbb Z/m_i\mathbb Z\). Let \(S\) comprise all residues with the ith digit in \(A_i\). Thus \(M=\prod_i m_i\) and \(|S|=\prod_i|A_i|\). The only different moduli used are 9, 63, 81 and 99. For each, the checker verifies that \(A_i\) contains no nonconstant sequence of five evaluations of a polynomial of degree at most two. Since the modulus is odd, its first three values \(a,b,c\) determine the two remaining values \(f=3c-3b+a\), \(g=3f-3c+b\). Checking every triple of permitted digits suffices.

Consequently any integer quadratic polynomial whose five consecutive values belong to a translate of \(S\) must be constant modulo \(M\) on those five times. Subtract the translating constant. Its least significant permitted digit must be constant. If \(P(t)=a+bt+ct^2\) is constant modulo an odd \(m_1\) on times zero through two, then \(m_1\mid2c\) and \(m_1\mid b+c\), hence \(m_1\mid b,c\). After subtracting the common digit, division by \(m_1\) leaves an integer quadratic to which the same argument applies. Induct over the modulus factors.

## Checking the radial band

When the stage specifies a band, keep those vectors with \(j\le\sum_i\lfloor z_i^2/t\rfloor<j+l\), with integer parameters \(t,j,l\) in the receipt. Their true squared norms have diameter at most \((l-1)t+d(t-1)<4M\). When the data specify no band, the alternative certificate \(d\lfloor m/2\rfloor^2<M\) holds.

Among the vectors meeting the band test, keep those for which \(\|z\|^2\) belongs to a fixed translate of \(S\) modulo \(M\). If \(K\) vectors passed the band test, averaging the shift over all \(M\) residues yields a translated set containing at least \(\lceil K|S|/M\rceil\) vectors. The least shift maximizing the number of vectors is a definite choice. Verification uses this counting argument without expanding the enormous set. Signed negation of a vector preserves both tests.

Suppose the encoded integers contained a nonconstant 5-AP. Consecutive second differences in the lowest digits are zero modulo \(B\) and have absolute value at most \(4m<B\). They vanish as integers. Peeling these digits and repeating shows the corresponding vectors are \(z(t)=u+tv\) for some nonzero \(v\in\mathbb Z^d\). Their squared norms form an integer quadratic with coefficient \(C=\|v\|^2>0\). The radius rule above gives \(M\mid C\). In a band the identity \(P(0)+P(4)-2P(2)=8C\) would force diameter at least \(4M\). Without a band the endpoints imply \(|v_i|\le\lfloor m/2\rfloor\), hence \(C<M\). Both are contradictions.

## Separation and mass

Given the previous largest permitted hull endpoint \(U\), compute for each \(r=1,2,3,4\) the minimum of \(\lfloor(U-1)/(r-1)\rfloor\) and \(\lfloor w/(4-r)\rfloor\), omitting the undefined term when its denominator is zero. Put \(g\) equal to one plus the largest of these four minima. Put the new integers at \(L+e(z)\), where \(L=U+g\), and replace \(U\) by \(L+w\). Any mixed increasing 5-AP would have its first \(r\) terms in the previous portion, the rest in the latest block. Its common difference would be at least \(g\), but no larger than the corresponding minimum by the two spans.

The centroid of the retained block is exactly \(L+w/2\) by sign symmetry. Jensen's inequality for \(1/x\) gives reciprocal mass at least \(2\lceil K|S|/M\rceil/(2L+w)\). Each such contribution is rounded down at \(10^{-60}\). The checker calculates \(K\) using coefficients of \((\sum_{z=-m}^m x^{\lfloor z^2/t\rfloor})^d\), with integer polynomial arithmetic. It independently computes the single-digit frequencies by integer square roots.

The initial head is evaluated directly. Partition its members other than 1 as \(n=b5^l+y+1\), where \(b=1,2,3\), \(0\le l<76\) and \(y\) has \(l\) permitted digits. With \(R=(b+1)5^l\), the finite positive series \(\sum_{j=0}^{128}(R-n)^j/R^{j+1}\) is a lower bound for \(1/n\). The integers \(R-n=5^l-1-y\) have \(l\) complementary digits in \(1,2,3,4\). The binomial theorem gives all needed moments exactly by induction. Summing the head and block lower bounds gives the displayed strict downward truncation.

For an independent comparison with the entire greedy sum, group the discarded terms with highest digit \(b\) at position \(l\ge76\) by their next four digits, of value \(c\). Every denominator is at least \((b5^4+c)5^{l-4}\), with \(4^{l-4}\) such terms. Sum the geometric series in \(l\), rounding each reciprocal \(1/(b5^4+c)\) upward at scale \(10^{-60}\). Subtracting this upper bound from the lower bound for the 100 added blocks yields the certified gain stated above.

## Replay and scope

Run `python3 check_splice.py > verified.json`, then `python3 check_head.py` with ordinary Python 3. No third-party packages are needed. The two data files are `adaptive_band.json` and `odd_radius.json`. The smaller proof and table for the coordinate-dependent Hamming-layer experiment are a separate study.

Behrend and Rankin introduced geometric techniques for sets avoiding progressions. Walker credits Wróblewski with interlacing a greedy 3-AP-free set with a denser Behrend packing. The calculation here concerns the value at five. No historical priority claim accompanies this certificate. [Walker (2025), p. 1](https://arxiv.org/pdf/2203.06045)

## A tighter comparison with the infinite greedy set

The second implementation computes an independent upper bound for the full benchmark. For a suffix y of length l in base five let z=(5^l−1−y)/5^l and let M_j be the sum of z^j/5^l over all admissible suffixes at all lengths l≥0, taking 0^0=1. Appending a digit gives z′=(z+c)/5 with c in {1,2,3,4}. The empty suffix contributes one to M₀ alone. Consequently M₀=5 and for j>0,

    (5^(j+1)−4) M_j = ∑_{i<j} binom(j,i) M_i ∑_{c=1}^4 c^(j−i).

The harmonic sum is 1 plus the sum over leading digits b=1,2,3 of ∑_{j≥0} M_j/(b+1)^(j+1). For each b the remainder after j=116 is at most 5/[b(b+1)^117], since 0≤z≤1. Subtracting that rational upper bound from the witness lower bound gives a gain strictly greater than 0.00000026853787749242454685088051. Both independent.py and moments_audit.py are included.

The first 13 rows alone already beat this greedy benchmark. The prefix and these 13 blocks give a sum greater than 7.87230489966142617354060255454501. This is a shorter witness for a strict improvement; all 100 rows yield the headline value.
