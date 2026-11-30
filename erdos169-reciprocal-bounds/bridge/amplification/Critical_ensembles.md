# What an ensemble of critical colorings can guarantee

Suppose a construction for Erdős 169 tries to amplify density by combining many binary colorings of the same interval, each avoiding monochromatic progressions. Along any arithmetic progression in a grid, each moving coordinate is injective, each such scalar path visits both colors in every coloring, and the times on the different axes are synchronized. These facts alone impose a sharp limitation. The following finite ordered-hypergraph model even has jointly independent, exactly balanced colors.

Fix integers k≥3, m≥1 and r≥1. Take X={0,1}^r × {1,…,m}; call the binary vector a vertex's signature. A permitted scalar path is any ordered list of k distinct vertices on which every signature bit varies. A grid path in X^d has, in every coordinate, either a constant or a permitted path, and at least one coordinate is nonconstant. Let α_d be the maximum fraction of X^d containing no grid path. Then

$$
2^{-d}\le\alpha_d\le 2^{-d}+
\frac{2^d-1}{2}\min\left\{1,\frac{d(k-2)}m\right\}^{2}.
$$

For each signature bit, its two classes avoid permitted scalar paths. The r coordinate colorings have the uniform joint distribution. When r≤k−1 and m≥k, these are all the scalar proper binary colorings, up to exchanging the colors: if an independent set of at least k points has no bit in common, start with one point and add at most one further point for each bit to produce variation in all coordinates. Pad to k distinct points to obtain a forbidden path. Thus every independent set of size at least k lies in one signature half. A two-coloring must partition X into complementary halves for the same bit, as |X|/2≥k and each independent class has size at most |X|/2. In particular one may take r=k−1 tending to infinity.

The model may also realize first failure of binary colorability at the next vertex. Order X arbitrarily, append a vertex z, and include all injective paths containing z. All prefixes through |X| are colorable. In any extension the class containing z has at most k−2 original vertices. If r≤k−1 and m≥k the other class exceeds the independent-set bound |X|/2. The original path relation on X is unaffected.

## Proof of the density bounds

The Cartesian power of any one signature half has density 2^{-d} and avoids every grid path. For the upper estimate, in each coordinate independently choose a uniform signature s, and one uniform actual point with signature s and another with its bitwise complement. The resulting binary cube has 2^d corners, each marginally uniform on X^d. Let Y be its number of corners belonging to a fixed path-free set S of density δ. Then E Y=2^dδ.

For a distinct pair of corners let J be the nonempty set of positions where they differ. Condition on all the signature choices and on the common actual coordinates outside J. The corners now fall independently and uniformly into paired residual boxes of m^{|J|} choices each. The two boxes use opposite signatures in every moving coordinate. Write A and B for their respective parts in S. If B is nonempty and |A|>(k−2)|J|m^{|J|−1}, pick k−1 points of A greedily so that on each moving axis their actual entries are all different. Before the last choice, at most (k−2)|J|m^{|J|−1} candidates are prohibited. Append any point of B. On each moving axis the new signature is complementary to the old one, so it differs in every bit and also differs from every previous actual entry. The chosen k grid points form a forbidden path. Interchange A and B to see both densities are at most d(k−2)/m whenever they are both positive. Consequently the conditional probability of joint occupation is at most min(1,d(k−2)/m)^2. Averaging and summing over unordered corner pairs bounds E binom(Y,2). The deterministic inequality Y≤1+binom(Y,2) yields the result.

For D≥1 the sum of these extremal densities through D lies between 1−2^{-D} and 1−2^{-D}+2^D D²(k−2)²/m². For example, taking m≥2^k and D≤k makes the upper error tend to zero with k. Even with k−1 independent critical binary colorings and arbitrary dependence between coordinate decisions, the available sum can approach the product baseline of one. There is no restriction to finite-state or label-only constructions. Arithmetic progressions are much more constrained than the model's moving paths. The estimate supplies no upper bound on actual arithmetic grids or f(k).

## A test that applies to arithmetic grids

Independently of how paths are defined, if δ>2^{-d} under the uniform model above, the same random cube has a pair of corners with joint occupation probability at least

$$
\eta=\frac{2^d\delta-1}{\binom{2^d}{2}}.
$$

For some choice of signatures and common fixed coordinates the two conditional box densities then have product ≥η. Each is at least η. If S is an actual arithmetic-grid construction and these two signature boxes are drawn from equal-size antipodal classes of actual colorings, there cannot be a true synchronized arithmetic progression with k−1 points in the first residual piece and its endpoint in the other. The same holds with the roles reversed. The sampling statement also applies to unequal classes when density is measured using the law that chooses an antipodal signature pair, then chooses one side equiprobably and one point uniformly on that side. It gives a finite test of which arithmetic restrictions a proposed gain exploits.

Run `python3 check_ensembles.py` for exact finite controls. These test the small models and the corner calculation. The uniform-in-k result follows from the proof above. Historical priority has not been assessed.

## Arithmetic controls

We applied the diagnostic to the project's original two-dimensional arithmetic witnesses. The two axes use the same balanced scalar coloring. The two residual boxes have signature pairs 01 and 10. The surrogate count enumerates every ordered choice of k−1 points from box 01 with all rows and all columns distinct, followed by one point from box 10. The arithmetic count separately checks the entire witness against all actual k-term progressions, including those parallel to a coordinate axis.

| k | Grid | Size of arithmetic witness | Sizes in boxes 01, 10 | Ordered surrogate paths of this form | Actual arithmetic paths |
|---|---|---:|---:|---:|---:|
| 3 | 8 × 8 | 26 | 8, 6 | 216 | 0 |
| 4 | 34 × 34 | 406 | 91, 117 | 47,189,142 | 0 |

These figures locate a finite discrepancy caused by dropping the constant-difference condition. They give no lower estimate for growing k. Replay with `python3 check_arithmetic.py`.
