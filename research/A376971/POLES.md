# A simple dominant pole in every residue of A376971

Darby Bailey with OpenAI Codex · 14 December 2026

This note uses the [unrestricted growth estimate](GROWTH.md), the [weighted estimates and concentration](SIDE.md), the [half-grid bound](HALF.md), and the first-cut decomposition in [RENEWAL.md](RENEWAL.md). The analytic step needs no additional numerical premise.

## Result

Let λ be the per-cell growth rate of fully symmetric polycubes and set ρ = λ^(−6). For each i in {0,1,2,3,4,5} there is a constant A_i > 0 such that

    a(6k+i) = A_i ρ^(−k) + O((ρ+η)^(−k))

for some common η > 0. In particular every one of the six consecutive ratios has a limit along its residue, with exponentially small errors. The two earlier strict comparisons at residues 3 and 5 have limiting ratios strictly below one.

This reduces the other eventual strict signs to comparisons of explicitly defined convergent series, provided the compared amplitudes are unequal. It does not establish the four missing signs or their finite starting thresholds.

## Cuts

All coordinates below refer to the integer chamber. For an occupied set of maximum height H, an integer h with 1 ≤ h < H is a cut if every site above h satisfies y < z−h. An irreducible set has no cut. The families considered are valid integer-centered shapes and strict tails, the latter being connected sets containing 001 with y < z.

Each of these families has an exponentially small fraction of irreducible members as a function of its cell mass n. We prove the stronger absolute bound

    number of irreducibles of mass n ≤ O((λ−δ)^n)

with some δ > 0. Strict tails are counted only at masses divisible by six. All estimates in the insertion argument use actual cells.

### Linearly many possible insertions

Use the concentration theorem in SIDE.md. Except for O((λ−δ₀)^n) sets, at least half the cells have y ≤ W₀ for some fixed integer W₀. For strict tails the same assertion follows by adjoining the origin, which injects them into valid shapes of size n+1. To transfer any fixed positive exceptional fraction from n to n+1, use half that fraction in the concentration theorem. In the full polycube y here denotes the second largest absolute centered coordinate.

At a given chamber height there are at most K = 48(W₀+1)(W₀+2)/2 cells from these sites, after expanding their orbits. Consequently the span of occupied heights, including both endpoints, is at least αn for α = 1/(2K). Connectivity forbids gaps. Apply concentration a second time, with the fixed fraction α/4, to obtain an integer W ≥ max(W₀,2) such that fewer than αn/4 cells have y > W, up to another exponentially small exception.

Consider seams h between consecutive occupied heights with h ≥ W. Call a seam good when every site above it obeys

    y < z−h+W.

Each bad seam belongs to an integer interval [z−y+W, z−1] from a site with y > W. In any component of the sites with y > W, some site has y = W+1 because the full set is connected and also has a site with y ≤ W. That first interval has length one in integers. Traverse a spanning tree of the component from that site. Moving one step in x keeps the interval, a step in y changes just its lower endpoint by one, and a step in z translates it by one. Each additional site therefore adds at most one new integer to the union. The total number of bad seams is at most the number of such sites, at most the number of their cells. Thus for all sufficiently large n at least γn seams are good, for example γ = α/2.

### Inserting and recognizing separators

At a good seam h, all sites of the original level h+1 have y ≤ W. All sites above h have y < z because h ≥ W. Insert q = W+2 levels after h, shifting the entire upper part up q. The first and last inserted levels consist of all sites 0 ≤ x ≤ y ≤ W. The W intervening levels have just their axial site. The insertion adds the same number B of cells each time, since all inserted sites have y < z, and translating the upper part preserves its costs.

Every original edge crossing the seam can be replaced by a path traversing the first triangle, the axial segment, and the last triangle. Each triangle connects to the axis by first decreasing x and then y. Thus the result stays connected. The origin and the low axial sites are untouched. Any y = z contact of an original valid shape lies below or at the seam, so the three mirror requirements are preserved. A strict tail stays strict.

Make these insertions simultaneously at any m distinct good seams. They may be adjacent. For each inserted block the height of its first triangle is a cut. Indeed the last triangle is W+1 levels higher, the axial intermediate sites satisfy the cut test, and later inserted triangles are even farther above. An original higher site at height z moves to a relative height at least z−h+q−1 above the first triangle. This is greater than its y by goodness.

Now suppose the original set was irreducible. For any original height index k with 1 ≤ k < H there was a witness z > k with z−y ≤ k. Unless an insertion separates k from that witness, its shifted version still prevents a cut at the shifted index k. If a seam h separates them, then k ≤ h < z and goodness gives

    h−W < z−y ≤ k ≤ h.

Thus each insertion can make at most W original height indices into cuts. Including the inserted levels, the new set has at most (W+q)m cuts. This argument also covers height indices below the first occupied level of a valid shape.

Mark the m cuts that are first triangles. Given the resulting chamber set and those marks, delete q consecutive levels starting at each marked height and close the gaps. This recovers the original set and all chosen seams. The number of possible markings of an unmarked output is at most 2^((W+q)m).

### Counting

Let I_n be the number of irreducible sets satisfying both concentration restrictions in one family, and let m = floor(τn) for a fixed sufficiently small τ > 0. Then

    I_n · binom(floor(γn),m) ≤ 2^((W+q)m) a(n + mB + e),

where e = 0 for valid shapes and e = 1 for strict tails, to which we adjoin the origin at the end. The binomial coefficient is at least (γ/(2τ))^m for large n, by the product formula. Since log a(s) = s log λ + o(s), choose τ so small that

    γ/(2τ) > 2^(W+q) λ^B.

The exponential rate of I_n is then strictly less than λ. Adding the two exceptional families from concentration preserves that strict separation. This proves the claimed irreducible bound.

## Extracting the asymptotics

Use ordinary generating functions in units of six. Write R and U for the generating functions of nonempty irreducible strict tails with and without an axial top, respectively. The complete strict-tail series includes the empty tail. Factoring at the first cut gives

    C(z) = (1+U(z))/(1−R(z)).

The cut condition forces exactly one edge across the cut and upper level 001 after shifting down. Any lower cut remains a cut when a strict tail is appended. Thus this factorization is unique. For full shapes the lower piece retains y = z and meets both other mirrors at the top axis.

By the irreducible bound R and U are analytic on a disk of radius strictly greater than ρ. By SIDE.md, C has radius exactly ρ. For 0 ≤ t < ρ the identity forces R(t) < 1. If R(ρ) < 1, nonnegative coefficients give analyticity of C on a larger disk, a contradiction. Hence R(ρ) = 1. The one-site axial tail gives a positive coefficient of z in R, so R'(ρ) > 0. On |z| = ρ equality R(z) = 1 requires every nonzero summand to have positive real phase, including that first term. Therefore ρ is the sole pole on its circle and is simple. Isolated zeros and compactness give a slightly larger disk with no other pole. Removing the polar term and using the Cauchy coefficient bound yields

    C_k = c ρ^(−k) + O((ρ+η)^(−k)),
    c = (1+U(ρ))/(ρ R'(ρ)) > 0.

For each residue i define P_i(z) by counting at z^k the irreducible integer-centered shapes of size 6k+i ending on the axis at height at least one. Define L_i by the other irreducible integer-centered shapes, plus all half-grid shapes of that residue. Both are analytic beyond ρ by the irreducible bound and HALF.md. Factoring again at the first cut gives

    Σ_{k≥0} a(6k+i) z^k = L_i(z) + P_i(z) C(z),

with a(0) set to zero. Each P_i is nonzero. The cores of masses 18, 26 and 88 in RENEWAL.md, and their versions with the center added, give all six residues. Each has a y = z contact at its very top, preventing any cut. Thus A_i = c P_i(ρ) > 0 and the asserted estimates follow, shrinking η if necessary.

For i = 0,2,4 define Q_i in the same way as P_i but omitting shapes containing 001. These count the relevant axial irreducibles for the family b. The omission of 001 is preserved and reflected by first-cut factorization because the tail starts at height at least two. The three nonempty examples for Q_i are the core 002,012,022 of mass 42 and the cores of masses 50 and 94 from RENEWAL.md. All have their y = z contact at the top, except the listed 50-cell core. For that core the site 012 prevents a cut at height one. Therefore Q_i(ρ) > 0 in every case.

The deletion identities now imply

    P_2(ρ) − P_3(ρ) = Q_2(ρ) > 0,
    P_4(ρ) − P_5(ρ) = Q_4(ρ) > 0,
    P_0(ρ) − P_1(ρ) = Q_0(ρ) − 1.

In particular a(6k+3)/a(6k+2) and a(6k+5)/a(6k+4) converge to constants strictly below one. The remaining eventual strict signs would follow from

    P_0(ρ) > ρ P_5(ρ),    Q_0(ρ) > 1,
    P_1(ρ) > P_2(ρ),      P_3(ρ) > P_4(ρ).

Equality in one of these comparisons would require control beyond the leading term. None of these four inequalities is assumed in the theorem.

## Finite stress tests

Run `python3 check_poles.py` with assertions enabled. The replay enumerates 47,523 integer-centered shapes and 7,776 nonempty strict tails through 150 cells. It checks both first-cut identities and tests 55,498 insertions with widths two or three and one to three inserted blocks. Each shortened-block control fails the designated-cut condition because its final triangle is one level too close. The finite tests supplement the argument without replacing any infinite estimate.
