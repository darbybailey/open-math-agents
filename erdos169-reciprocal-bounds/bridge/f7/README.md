# An oriented product bound for seven-term progressions

There exists a finite set of positive integers with no nonconstant seven-term arithmetic progression and reciprocal sum strictly greater than **13.49761344113912418802728920803509**. Its mass exceeds the full classical base-seven greedy sum by more than **0.00000403938715512234629774591189**. Both bounds are computed with directed exact arithmetic. They concern the fixed value f(7) in Erdős Problem 169. Historical priority has not been established.

Run `python3 verify.py` using ordinary Python 3 with assertions enabled. Compare its two lower estimates with `result.json`. The witness data in `witness.json` specifies the 100-digit head and 80 triples. All other choices below have finite search spaces. Where several shifts or reflections maximize the specified quantity, choose the first in numerical order.

## Zero fiber

The first component is the 100-digit greedy head and the 80 blocks of [the underlying construction](Inner_construction.md). That document proves their seven-term freeness and separation for every permitted shift and reflection. The next change concerns which orientations and shifts we choose to maximize reciprocal mass.

Let b be the least odd integer greater than 3m. Each block has its enclosing interval [L,L+w]. Write z=x−m for a centered lower digit from the parity-sieved set, and allow the full centered top digit from −m to m. The downward orientation maps each accepted tuple to

    L + w/2 − Σ z_i b^i .

Let a be the count of removed odd lower digits 1,3,…,2a−1. Among all 2m+1 centered digits the sum is zero. The removed centered digits sum to a²−ma. A uniform kept lower digit therefore has mean μ=(ma−a²)/T, with T=2m+1−a. Each digit vector survives a fraction (4/7)^r of the shifted radius tests. This fraction is independent of the coordinates. The mean reciprocal sum over all shifts therefore equals the unsieved mean over uniform independent digit vectors multiplied by V=(2m+1)T^(d−1)(4/7)^r. Some single shift attains at least this mean. Fix a mass-maximizing shift for each block in the zero fiber.

Write Q=b^(d−1) and X=L+w/2−μ(1+b+⋯+b^(d−2)). Conditional on the unrestricted top digit z, the mean point is X−Qz. Jensen's inequality for 1/x gives the following stage bound before selecting the maximizing shift:

    V/(2m+1) · Σ_{z=−m}^m 1/(X−Qz).

Method A evaluates a lower bound using the positive even powers through degree 32 of the symmetric geometric expansion in Qz/X, with the digit power sums evaluated by telescoping. Method B partitions the leading digits into at most 96 intervals. About each midpoint it retains even central moments through degree 6. In either expansion the symmetric paired terms are nonnegative and the geometric ratio has absolute value below one. The program checks this last inequality on each stage or bin. The two methods enclose the finite greedy head by distinct raw and normalized digit-moment recurrences. A literal control enumerates 576 digit vectors and seven shifted sets and compares both estimates to their exact average.

## Finite outer product

Let N be the last upper endpoint and C be 6^100 plus the sum of ceil(V) over the 80 stages. Construct an independent inner fiber B of at least C elements in [1,N] by maximizing cardinality over the shifts of each stage. In each nonzero fiber below, retain whichever of B or its whole reflection N+1−B has greater translated reciprocal sum.

Let J consist of all integers represented by at most 64 base-seven digits from 0,…,5. This set is seven-term-free. For a putative nonconstant progression, take the first digit at which its step is nonzero after removing powers of seven. That digit would cycle through all seven residues. The final set uses the zero fiber above and, for each positive j in J, the selected copy in 2Nj+[1,N].

For any progression in this union write its terms as 2Nj_i+s_i with 1≤s_i≤N. Each second difference of the s_i has absolute value at most 2(N−1) and is divisible by 2N, so it vanishes. Thus the j_i form a progression in J and must all coincide. Within that fiber the seven-term freeness of its inner set forces the original progression to be constant.

For each fixed j>0 reflecting and averaging shows that its chosen fiber contributes at least 2C/(4Nj+N+1). Method A sums a second Jensen lower estimate after grouping by length and at most four leading digits. For a suffix of length s, the average suffix integer is 5(7^s−1)/12. Method B evaluates all indices of length at most five directly, then groups by five leading digits and pairs each longer suffix with its digitwise complement. The pair's suffixes sum to 5(7^s−1)/6. Both paths count exactly 6^64−1 nonzero indices. All floors in the computations round down.

| Calculation | Certified lower floor |
|---|---:|
| Method A, zero fiber | 13.49761323667133132643539296510111 |
| Method B, zero fiber | 13.49761323667133132643539296839959 |
| Method A, extra fibers | 0.00000020446779286159189624293398 |
| Method B, extra fibers | 0.00000020446780910069225799296450 |
| Method A, full set | 13.49761344113912418802728920803509 |
| Method B, full set | 13.49761344113914042712765096136410 |

The common result uses the smaller complete estimate before final decimal rounding. The greedy upper comparator and its explicit remainder are given in [the inner construction](Inner_construction.md). The code verifies strict inequalities against the displayed floors. This is an averaging construction with finite deterministic tie rules, so enumerating a particular shift for all 80 large blocks is unnecessary for the existence assertion.

The small control and the two rational calculations replay the arithmetic. The general mathematical ingredients, including Jensen's inequality, the norm argument, and separation of the product fibers, are set out here for independent checking. This package does not contain a Lean formalization.
