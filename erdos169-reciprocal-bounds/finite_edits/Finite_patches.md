# A finite modification strictly improves the greedy five-term reciprocal mass

Use zero-based coordinates x=n−1. Write K for the nonnegative integers with no base-five digit 4 and G=1+K. The set K is 5-AP-free by looking at the lowest nonzero digit of a common difference. This note constructs a finite deletion and a finite addition to G whose reciprocal mass exceeds the full mass of G by more than 3.357×10⁻¹⁴. No global optimality or priority is asserted. The patch is specified by finite maximization of modular shifts; only its existence and mass guarantee are needed. Listing the enormous set is unnecessary.

## Removing finitely many blocks

Set M=3379, whose base-five representation is 102004. At scale H=5^h, allow additions at x=MH+u, 0≤u<H. These points are outside K. For each integer v in cover.json, remove all greedy x with ⌊x/H⌋=v. These 55 positive greedy high prefixes each have 4^h admissible suffixes. Their total removed reciprocal weight is at most C(4/5)^h, where C=∑1/v<0.013559.

If x is the minimum of an arithmetic progression and x+d through x+4d lie in K, then d<2083H. To check this without iterating H, process the six digit columns spelling M after the h low columns. The incoming carry for u+i(d mod H) lies between 0 and i. Given the six-digit block z of d, its output suffix and the carry for term i are the remainder and quotient of (M+iz+c_i)/5⁶. Enumerating all 5⁶ z leaves just carries (0,0,0,0) and (1,2,3,4). Beyond these columns x has only zero digits. From the former only difference digit 0 is possible; from the latter only 4 is possible and the carry remains unchanged. The latter cannot finish on a finite nonnegative d. The largest z admitting the former carry is 2082. This calculation allows all possible incoming carries independently and therefore gives a valid upper bound.

Allow multiple scales such that every older addition is below H at any later scale. In a progression using some additions take its highest addition scale. If two or more terms are from that scale then d<H and every term has a high quotient between M−4 and M+4. Every greedy high quotient there is deleted. No older addition is in that interval. A mixed progression is impossible. A progression consisting solely of additions from this scale is excluded by the construction below.

Suppose just one highest-scale addition occurs, at position j=0,…,4. Every other term is greedy, or is an earlier addition of high quotient 0. Thus every other high quotient belongs to K. For j=0 all four are truly greedy, and the forward bound applies. For j>0 positivity gives d≤x/j. Write d/H=b+t, u/H=a, 0≤a,t<1. The four high quotients are M+(i−j)b+⌊a+(i−j)t⌋ for i≠j. The verifier checks that whenever all four high quotients belong to K, at least one is in the deletion list. Since the list contains only positive quotients, an older addition cannot replace the term hit. This proves the mixed-progression exclusion.

For the exact finite floor-pattern check, changes in the order of the intercept breakpoints in a occur at t of denominator at most 4, from intersections of the lines a+(i−j)t∈ℤ (including i=j for the boundary). Their ordered union is contained in the multiples of 1/12. Sampling t on the grid of step 1/24 includes all boundary events and a representative of every complementary interval. At those t, the intercept breakpoints are multiples of 1/24, so the step 1/48 suffices for a. A breakpoint itself and each open interval are both sampled. This gives 14 patterns for each j, including coincidences and either orientation of the floor offsets. The certificate uses only integer arithmetic for this check.

## A dense five-term-free patch

At each scale choose the parameter tuple (D,m,T,b,n,J,r) in parameters.json and write L=b^T. Form the residue set S modulo L whose T base-b digits z are in [0,n−1] and satisfy ∑z²≡r mod J. The dynamic program computes its cardinality c exactly. Here b>4(n−1) is odd and gcd(J,6)=1.

Any five residues of S whose third differences are zero modulo L have all five digit vectors identical. In fact at each digit a third difference is between −4(n−1) and +4(n−1), hence zero if divisible by b. Inductively remove the low digits. Each digit column z_i, i=0,…,4, is an ordinary polynomial of degree at most two on those arguments. Put u=Δ²z. Since z₀−2z₂+z₄=4u, |u|≤⌊(n−1)/2⌋. The fourth difference of ∑z_i² equals 6∑u² (the leading term has coefficient ∑u²/4). The five norm values are congruent modulo J, so J divides ∑u². Since J>T⌊(n−1)/2⌋², every u vanishes. Now all digit columns are affine and the second difference gives 2∑v² for their slopes v. Each |v|≤⌊(n−1)/4⌋, forcing v=0 by the same upper bound. This proves the assertion and applies after an arbitrary common shift modulo L.

Take the D-digit integers with digits 0,…,m−1 in base B=2m−1. The highest such integer is (B^D−1)/2 < H. Among the L common shifts modulo L choose one maximizing the count of these vectors y whose squared norm falls in the shifted set S. Averaging over shifts gives a retained count at least ⌈m^D c/L⌉. To be completely definite use the least maximizing shift.

A five-term progression of retained integers gives an ordinary affine progression y_i=y₀+iv of digit vectors. The second differences vanish at each digit because their absolute value is ≤2(m−1)<B. Then Q_i=∑y_i² is quadratic, so its third differences vanish. The preceding residue-set assertion shows that Q_i are constant modulo L. Taking second differences yields L dividing 2∑v², hence ∑v² as L is odd. The parameter check ensures L>D⌊(m−1)/4⌋²≥∑v². Thus v=0. Translation by MH gives the desired five-term-free insertions, each with reciprocal weight at least 1/((M+1)H).

## Exact mass and scope

Nineteen scales h=124,130,…,232 satisfy the separation since 5⁶>3380. Form the union of their insertions with G minus all listed greedy blocks at these scales. Distinct patches do not overlap, and deleting at a later scale never removes a previous addition. Earlier deletions refer only to original greedy elements. The total gain is bounded below by the sum of the 19 quantities

    ceil(m^D c/L)/((M+1)5^h) − C(4/5)^h.

Each is strictly positive. The baseline lower bound is independently recomputed by the finite nonnegative moment expansion in verify.py, following the previous greedy enclosure: for a leading digit d∈{1,2,3} and j low digits of value v, set z=(5^j−1−v)/5^j. The geometric expansion of 1/(d+1−z) gives the triangular moment recursion implemented there, truncated with a nonnegative remainder. Both gain and total are rounded downward. See results.json for exact decimal floors.

Run `python3 verify.py` with Python 3 from this directory. Only integers and rational arithmetic enter certification. The optional SciPy cover generator is not needed. The two levels of squared norms use the classical Behrend–Rankin idea. The finite edits, quantitative constants, and greedy carry checks are specific to this calculation. The result addresses k=5 only.
