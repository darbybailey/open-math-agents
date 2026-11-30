# A sparse obstruction with unique pair completion

A scalar arithmetic progression is determined by its first two points, and each is strictly monotone in the ambient order. We show that these restrictions, even combined with simultaneous independent balanced colorings and first failure of two-colorability, still does not force density amplification. The result concerns ordered hypergraphs modeling these hypotheses. The scalar relation in the model is not the progression relation on an interval.

## Theorem

Fix k≥3, r≥1, D≥1 and γ>0. There is a finite ordered set X and a relation of ordered paths of length k with the following properties.

1. X admits r jointly uniform binary colorings. Every scalar path sees both values of every coloring.
2. Every scalar path is strictly monotone in the given total order. Any unordered pair of distinct vertices occurs in at most one path support. Each support has one prescribed ordering and its reverse. In particular, specifying the first two points gives at most one completion.
3. Every initial segment is two-colorable. After appending one new vertex z and some paths containing z, no two-coloring avoids a monochromatic path. The extended relation still satisfies the same bound on unordered pair occurrence.
4. On X^d a path uses in each coordinate either a scalar path in its given time order or a constant, with at least one moving coordinate. For all 1≤d≤D the maximum path-free density α_d obeys
   $$2^{-d}\le\alpha_d\le2^{-d}+\gamma/D.$$
   In particular the sum through D is at most 1−2^{-D}+γ.

One can take r=D=k and γ=1/k separately for each k. For example, r can even grow faster than k in this formulation. We only prescribe r colorings and do not require them to exhaust the possible colorings.

## Construction of the scalar path measures

Let Σ={0,1}^r and X=Σ×[m] for a sufficiently large multiple m of k−1. Order X by signature and then by copy index. Write s' for the bitwise complement of s. For each s consider all ordered k-tuples whose first k−1 vertices have signature s and last vertex has signature s'. Require the first k−1 vertices to be strictly ordered toward the last signature class. If s precedes s', they must increase in copy index, and otherwise decrease. Thus the entire tuple is strictly monotone. Retain each possible ordered tuple independently with probability m^{3/2−k}. A retained tuple will generate one path support and its reverse order. Initially count only its generating order when defining the measure below.

Choose one antipodal pair s₀,s₀'. In each of these two classes partition the vertices into disjoint blocks of size k−1. Reserve the pairs inside these blocks for edges through z. Delete all sampled tuples containing such a pair. Also delete all sampled tuples sharing two or more vertices with any other sampled tuple, in any positions. The remaining supports have pair multiplicity one. Every retained path sees both values of every signature bit.

For each fixed s let μ_s be the uniform law on the surviving oriented tuples generated at s. Let ν_s choose k−1 distinct vertices uniformly without replacement in class s, put them in the prescribed order, and choose its last vertex independently uniformly from s'. For every ε>0, m can be chosen so that simultaneously for all s and all choices of vertex subsets F₁,…,F_k,
$$
\left|\mu_s(F_1\times\cdots\times F_k)-\nu_s(F_1\times\cdots\times F_k)\right|\le\varepsilon.
$$

Here are details. For every rectangle the expected pre-deletion count is exactly c_m ν_s of the rectangle, where c_m equals m binom(m,k−1) m^{3/2−k} and is asymptotic to m^{3/2}/(k−1)!. The Bernoulli sum has mean at most m^{3/2}. Bernstein's inequality bounds the chance of a deviation ≥m^{11/8} by 2 exp(−c m^{5/4}). There are at most 2^{km} relevant rectangles per signature. The finite union over all rectangles and s succeeds with probability tending to one. Across signatures, O_{k,r}(m^{2k−2}) pairs of distinct candidate tuples share at least two actual vertices. The expected number of sampled colliding pairs is therefore O_{k,r}(m). The number of reserved pairs is O_k(m), so the expected number of sampled tuples hitting one is O_{k,r}(m^{1/2}). By Markov's inequality the combined deletion count is at most m^{5/4} with probability tending to one. The all-vertices rectangle then normalizes each surviving count by (1+o(1))c_m. This proves the simultaneous discrepancy claim.

## First failure at one added vertex

Take any proper binary coloring on X, and a color having relative frequency a≥1/2 in class s₀. Write b for its relative frequency in s₀'. There is no monochromatic path, so b binom(am,k−1)/binom(m,k−1)≤ε by rectangle discrepancy. For sufficiently large m and a≥1/2 the binomial ratio is at least 3^{1−k}. Thus b≤3^{k−1}ε. Taking ε sufficiently small makes the other color a majority in s₀'. Applying the opposite signature pattern to that color shows its frequency in s₀ is at most 3^{k−1}ε as well. Choose ε so that 3^{k−1}ε<1/(k−1). There are m/(k−1) disjoint reserved blocks in each class. At least one is monochromatic for the majority color, and the two majority colors differ. Append a vertex z and add a new path in increasing order on z together with each reserved block, as well as its reverse. Either color for z now creates a monochromatic path. Since the blocks are disjoint and original paths omitted their internal pairs, the pair multiplicity is still one. Any order of the original X realizes the initial-segment assertion.

## Tensor proof for arbitrary subsets of the grid

Independently on each axis choose a uniform signature and actual points independently uniform in that signature class and in its antipodal class. The resulting 2^d corners are marginally uniform over X^d. Consider a distinct pair of corners, and condition on all signatures and the common coordinates outside the j≥1 axes where the corners differ. The two residual boxes have the form ∏[s_i] and ∏[s_i'], each of size m^j. Let the portions of a path-free set S in these boxes have relative densities a,b.

On each moving coordinate independently sample a tuple from μ_{s_i}. The rows in times 1,…,k−1 lie in the first box and the last row in the antipodal box. The probability that all k rows belong to S is zero. Replacing one coordinate law μ by ν changes this probability by at most ε. After conditioning on all other coordinate-tuples, membership in S is an intersection of k separate tests, one for each of the k entries of this coordinate. The product of the j ordered laws ν thus gives joint membership probability at most jε.

Fix a target η>0 and suppose ab≥η, so a,b≥η. Take an integer L≥4D(k−2)/η and m≥L. On each of the j axes of the first box sample a uniform L-element subset, then sort its indices toward the antipodal box. The expected number of A points in the resulting subgrid is aL^j. Since this count never exceeds L^j, with probability at least a/2 it is at least aL^j/2. The indexed subgrid [L]^j is partitioned into at most L^j−(L−1)^j≤jL^{j−1} diagonal chains with direction (1,…,1). At the stated occupancy one chain therefore contains at least k−1 points of A. All their moving coordinates are strictly monotone in the desired directions.

A given such ordered chain of k−1 points in the full first box appears in the random subgrid with probability at most (L/m)^{j(k−1)}, since on each axis k−1 distinct actual coordinates have to appear. The full box thus contains at least (a/2)(m/L)^{j(k−1)} such chains. Each is equally likely in the ordered product laws ν and has probability binom(m,k−1)^{-j}≥m^{-j(k−1)}. The last point is independently uniform in the second box. Consequently after replacement the probability that all k rows belong to S is at least
$$
(a/2)b L^{-j(k−1)}\ \ge\ (\eta/2)L^{-D(k−1)} .
$$
Choose ε<(η/(2D))L^{-D(k−1)} to contradict the upper bound jε. Thus every conditional pair of residual pieces satisfies ab<η.

Let Y be the number of occupied random corners. E Y=2^dδ for δ=|S|/|X|^d. Each pair is occupied with probability at most η. From Y≤1+binom(Y,2),
$$
\delta\le 2^{-d}+\frac{2^d-1}{2}\eta.
$$
Choose η so that this last error is at most γ/D for all dimensions through D. The product of a single signature-bit half remains path-free and gives the lower bound.

The random choice is used only for existence of a finite obstruction. The proof does not give a quantitative upper bound for f(k). The arithmetic difference between consecutive terms, and the organization of different scalar progressions as translates and dilates, remain available for actual interval constructions.

## A finite test and the missing arithmetic identity

The script `python3 check_sparse.py` constructs a 40-point, 192-path-support instance for k=3 and r=1 by a deterministic seeded greedy algorithm. Enumerating its binary colorings up to exchange gives exactly one balanced solution. After adjoining a 41st vertex and 20 paths the extension admits no proper two-coloring. Every unordered pair remains in at most one support. The small example checks these structural assertions. The density estimate in arbitrary dimension follows from the probabilistic proof.

The finite model also permits a direct test of its distinction from arithmetic. For each prescribed triple (a,b,c), put the linear equation h(a)−2h(b)+h(c)=0 on a scalar coordinate h. The matrix has rank 39 modulo the prime 1009, so its rational rank is at least 39. Its rows sum to zero and it has 40 columns, hence the rational solution space consists exactly of constant maps. No injective rational labeling could make these triples arithmetic. Actual interval progressions at least admit both the constant and the identity labelings. This supplies an explicit test of a global compatibility condition that pair multiplicity does not capture.
