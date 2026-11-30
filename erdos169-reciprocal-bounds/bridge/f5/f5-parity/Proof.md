# A finite five-term-progression-free set above the greedy benchmark

The object is the supremum f(5) of reciprocal sums over subsets of positive integers with no nonconstant arithmetic progression of five terms. The finite witness comprises the complete 62-digit head of the classical base-five greedy set and 156 finite blocks. The current floors and the product extension are given by the top-level verification. All decimals are rounded down. Historical priority is unassessed. All schedules and digit alphabets are in the packet.

## Digits and their order

The greedy set consists of integers n≥1 for which n−1 has only base-five digits 0,1,2,3. At the first base-five digit affected by a progression's common difference, every digit appears. This proves the initial head is free of nonconstant five-term progressions.

For each block let B be the least odd integer exceeding 3m, T be the digits x in [0,2m] satisfying x>2m−(B+1)/2 or x even, and let z=x−m. Each of the least significant d−1 coordinates uses T or its reflection 2m−T, with the orientation fixed throughout the block. The most significant coordinate uses every digit from 0 through 2m. The code e(z)=∑(z_i+m)B^i lies in [0,w], with w=2m(B^d−1)/(B−1). Its eventual location is L+e(z), L a positive integer.

**Lifting lemma.** Any five-term modular progression in T has representatives forming an ordinary integer progression. If both forward differences D and D−B occurred, reverse the order if necessary so D>B/2. Both magnitudes must then be at least B−2m and at most 2m. Since 2(B−2m)>2m, two consecutive differences of like sign are impossible. The positive and negative jumps alternate. The two initial points of positive jumps lie between 0 and 2m−D and are both even by the sieve, but their difference 2D−B is odd. This contradiction proves the assertion. Reflection preserves it. Starting with the scalar progression after subtracting its fixed block origin, apply the modular lemma at the units place. Subtract the recovered ordinary affine sequence and divide each value by B. The remaining quotients form an ordinary integer progression. Repeat exactly d−1 times. The resulting scalar quotients are precisely the most significant digits. They already form an ordinary progression, so that coordinate needs no modular sieve. The whole vectors form an ordinary progression u+tv. Coordinate reflection about m preserves affinity.

## The radius restrictions

The mixed odd radices of a row have product M. Let S consist of the integers mod M with each corresponding digit in its stated alphabet. For each individual radix, verify.py exhausts the triples of first values of a quadratic modulo that radix. If three such values are a,b,c, the last two are 3c−3b+a and 3(3c−3b+a)−3c+b. Only constant traces survive. Constancy at times 0,1,2 modulo an odd radix implies that the coefficients of t and t² are divisible by that radix. Removing the first common digit, dividing by the first radix, and iterating proves that a quadratic remaining in any translate of S is constant modulo M. In particular M divides both nonconstant coefficients.

The row lists an offset o and a finite set D of nonnegative integers. Verify D forbids every integer sequence a+bt+ct² at t=0,…,4 with b even and c>0 integral. The first three values force 2c from their second difference. They force b from their first difference minus c. Thus this check is finite and direct.

For R=∑z_i², keep a vector only if floor((R+o)/M) belongs to D. To count conservatively, put j=∑floor(z_i²/s), s the row's positive bin width. The verifier keeps a bin only if every possible quotient of integers between sj+o and sj+d(s−1)+o belongs to D. Also impose R mod M in a translate of S. Choose the shift and the coordinate orientations maximizing the block's reciprocal mass, resolving ties by the smallest tuple in lexicographic order. This designates a finite set without storing its individual elements.

On a nonconstant vector progression the squared norm is a+bt+ct², with b=2u·v and c=‖v‖²>0. The low radius condition forces M dividing b and c. As M is odd, b/M is even. Hence the five quotients floor((R+o)/M) form an integer quadratic with even linear term and strictly positive integral leading term. The high radius condition excludes it. The proof applies to every orientation and shift.

## Joins between blocks

Cover the greedy head by 16 intervals. Fix the top two digits of n−1 and allow all lower digits in their total span. When at most four earlier blocks exist, keep every earlier block interval and the 16 greedy intervals separately. Thereafter keep the last four block intervals and cover everything before them within one interval from 1 to the earlier endpoint.

In an increasing five-term progression that crosses into the newest interval, r=1,2,3,4 terms precede it. For each nondecreasing chain of r old covering intervals [l_i,u_i], an integer step v≥1 is possible exactly when the intervals [l_i−iv,u_i−iv] have a common integer point. For i<j this imposes the two bounds ceil((l_j−u_i)/(j−i))≤v≤floor((u_j−l_i)/(j−i)). Also (4−r)v≤w when r<4. If the intersection of these step bounds is nonempty, the largest possible first new term is min_i(u_i+(r−i)v), maximized at the largest admissible integer v since all the slopes are positive. Choose L one above the maximum across all splits and all ordered chains. Every mixed progression is excluded. These conservative choices depend only on bounding intervals, so the maximizing shifts chosen in distinct blocks are compatible.

## Exact reciprocal mass

Average over all M shifts of the low radius filter and all coordinate signs. Every allowed vector has inclusion probability |S|/M under the shift. Independent reflections allow its individual signs to be symmetrically averaged, including when T itself is asymmetric. Fix the absolute highest coordinate r. Jensen's inequality over lower signs gives mean reciprocal at least 1/(c+xB^(d−1)) for either choice x=±r, c=L+w/2. Averaging the two choices gives c/(c²−r²B^(2d−2)), increasing in r. The verifier uses the smallest absolute coordinate in each top-digit bucket to bound this from below. All radius counts and rounding are exact.

Put P(y)=∑_{x∈T}y^floor((x−m)²/s). The coefficient array of P^(d−1) counts lower coordinates. Form the separate leading-digit distribution from every x in [0,2m]. Combine the lower-coordinate array with each top-digit bucket count and the recorded allowed intervals of the total bucket index. Coefficients can be evaluated by integer polynomial powering in a packed representation whose field radix exceeds the total coefficient sum. Each contribution is rounded down at scale 10⁶⁰ before summation.

The reciprocal of each greedy-head term with leading digit b and l suffix digits is bounded below by the positive finite expansion ∑_{j=0}¹²⁸ (A−n)^j/A^(j+1), A=(b+1)5^l. Since n=b5^l+y+1, the digits of A−n=5^l−1−y are in {1,2,3,4}. The binomial theorem gives all needed moments. For the full infinite greedy sum, let m_j be the sum over all suffix lengths of the normalized jth moments weighted by 5^(−l). Then m₀=5 and, writing p_s=∑_{c=1}^4 c^s,

    (5^(j+1)−4)m_j = ∑_{i<j} binom(j,i) m_i p_(j−i).

The full sum equals 1+∑_{b=1}³∑_{j≥0}m_j/(b+1)^(j+1). Normalized suffix values are at most 1, so the remainder for each leading digit b after j=116 is at most 5/[b(b+1)^117]. The comparison with the whole greedy set uses this upper enclosure.

Run `python3 verify.py` with assertions enabled. The checker requires only the Python standard library. The full result is a written proof accompanied by exact computation. The geometric digit method follows the Behrend–Rankin approach. Walker credits Wróblewski with interlacing a greedy set and a Behrend packing for three terms. [Walker, §1](https://arxiv.org/html/2203.06045v2) · [Erdős Problem 169](https://www.erdosproblems.com/169)
