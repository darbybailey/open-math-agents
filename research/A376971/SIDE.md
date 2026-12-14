# The strict-tail rate and concentration near the axis

Darby Bailey with OpenAI Codex · 14 December 2026

Let C_k count connected integer chamber sets containing 001, with y < z everywhere and total orbit weight 6k. Let λ be the unrestricted per-cell growth constant from [GROWTH.md](GROWTH.md).

## Results

1. The strict-tail count satisfies C_k ≥ (14817/10000)^k / 8 for every k ≥ 0, with the empty tail at k = 0.
2. The common growth rate is exactly lim C_k^(1/k) = λ^6. In fact log C_k = 6k log λ + O(k / log k).
3. For every ε > 0 there are constants W and c > 0 such that for all large n, at most an exp(−cn) fraction of the symmetric n-cell shapes have at least εn cells whose second largest absolute centered coordinate exceeds W. This is a statement about the fraction of cells in an unrestricted shape. It does not impose an absolute bound on the maximum width.

Thus at 6k+1 the two main terms b(6k) and C_k in the deletion formula have the same exponential rate. The half-grid term is exponentially smaller. The rate comparison alone cannot decide the sign. These proofs rely on finite integer certificates and are not formalized in Lean.

## Stronger lower bound

Use the [strict-tail renewal construction](RENEWAL.md) with y ≤ 5, x ≤ 1, a per-layer cap of 25 units of six and truncation at 176. Specifically, a cut at height h requires all sites above h to satisfy y < z−h. Level h+1 must then be an isolated axial site within that layer, joined to the axis at h. This gives unique splitting at the first cut. Stacking preserves the restrictions.

For the restricted family let c(k) count all tails, u(k) those ending on the axis, with c(0) = u(0) = 1, and r(k) the number of nonempty irreducible axial tails. The layer transfer stores the occupied sites and their connectivity partition. Each old component must meet the new layer, whose horizontal components merge through shared old components. A tail may terminate exactly at a one-component state. The resulting 3,887 states and 1,254,769 transitions give the table in wide.txt, independently checked by a flood-fill transfer. Use

    r(k) = u(k) − Σ_{1 ≤ j < k} r(j) u(k−j).

The integer checks in wide.py give 8 c(k) ≥ (14817/10000)^k through 176, and

    Σ_{j=1}^{176} r(j) (10000/14817)^j > 1.

For k > 176, append a retained tail of mass k−j to an irreducible axial one of mass j ≤ 176. The first cut identifies j and both factors, so induction proves the bound. This also raises the exponential base in the two earlier lower bounds for the gaps starting at 50 and 94.

## A weighted bound for the side of the chamber

On the integer region x ≥ 0, y ≤ z, with no restriction between x and y, use the ordinary unit edges and the costs

    h(x,y,z) = 6 · 2^[x>0] · 2^[y<z].

In the portion of the original chamber with x < y these costs equal half the true orbit sizes. Put t = 8772/10000. For every fixed root the sum of t raised to the total cost over all finite connected sets containing that root is at most 4. We describe the exact upper certificate.

A state has a nonempty set M of at most two required sites and a disjoint set F of forbidden sites. Count finite occupied sets containing M and avoiding F, with a mark from M in every component. For an upper bound one may discard forbidden sites at any time. The empty mark set permits just the empty configuration, of weight one.

Choose a pivot p in M. Among its neighbors outside M and F, select the subset of occupied sites in every possible way. Charge t^h(p) and remove p. The new marks consist of the surviving marks and the selected neighbors. The new wall consists of F, p and all rejected neighbors. Every surviving component has a mark since each component detached by deletion contains an occupied neighbor.

Split the new marks into an ordered list of groups of size at most two. For a fixed occupancy, assign every occupied site to its closest group in the induced occupied graph, ties going to the earliest group. Every assigned site has a shortest path to one of its group marks staying in that group. Otherwise a closer or equally close earlier group along the path would also win at the original site. Thus the part assigned to a group G has one of its marks in every component. It also avoids the following sites in addition to the new wall, always excepting G itself.

* The other marks.
* Every neighbor of an earlier mark, meaning a mark in a group before G.
* Every neighbor of another group's mark that is not a neighbor of G.

Indeed a nonmark adjacent to an earlier mark loses even a tie, and a nonmark adjacent only to competing marks has strictly greater distance to G. The ordered tuple of parts recovers the original occupancy after restoring p. Multiplying upper bounds for the parts can therefore only overcount. Retain in each part just the forbidden sites at Manhattan distance at most two from its marks.

## Finite representations

The graph and costs are unchanged by translation along (0,1,1) or reflection (x,y,z) ↦ (x,−z,−y). Normalize the minimum y of the marks to zero, choosing the lexicographically smaller orientation of the ordered marks and wall. Also cap at two both the minimum x of the marks and the minimum z−y of the marks. This means translating the entire local record by constant offsets in x and z to decrease any larger minima to two. Since the retained wall is within two steps, its translated sites remain in the region.

Capping is a classification of possible placements, not an assumption of translation invariance in x or z. For each minimum at the cap, the checker tests two actual placements, with that minimum at two and at three. The second represents every larger value. To see this, the new marks lie at old marks or one step from the pivot. When a minimum is at least three, all new marks are at least two from that boundary in the corresponding gap. Their costs and comparisons do not change upon moving farther away. Every site in a generated wall is at most two steps from an old mark. All such sites have the same legality in these placements. Relative positions, sorting comparisons, ties, and clipping to radius two are preserved. Child capping therefore produces exactly the same child keys. The two minimum choices are independent.

The pivot minimizes the number of available neighbors, breaking ties by cost and then coordinates. To split the new marks, take a least-cost mark, ties by coordinates, and if available pair it with the nearest remaining mark within two steps, ties by cost and coordinates. Repeat until none remain. These choices affect the tightness of the certificate and are specified in side.py.

The file side.tsv has three tab-separated fields per row, giving a numerator, the marked triples and the forbidden triples. Divide each numerator by 10^10 to obtain V. For every represented placement the checker verifies by integer arithmetic

    0 < V ≤ 4,
    V ≥ t^h(p) Σ_{neighbor selections} ∏_{groups G} V(child G).

All children have supplied entries. For configurations truncated by a bound on the number of occupied sites, these inequalities apply inductively since the pivot was removed. Taking the increasing limit gives the claimed upper bounds. All nine possible single-root classes with empty wall are present. The replay checks 24,444 states, 53,536 placements and 350,169 branches.

## Identifying the rate

Write δ = t^(−1/2). We have δ < (14817/10000)^(1/6) ≤ λ because 14817·8772³ > 10000⁴. The [half-grid bound](HALF.md) has a still smaller exponential base. For a connected chamber piece of integer weight W, rooted at a fixed site, the number of possibilities is at most 729 δ^W if x > 0 throughout or y−x > 0 throughout. The former uses the half-grid tree estimate since every sign is active, the latter the side bound. When both conditions fail this assertion is not needed.

Use the finite families of GROWTH.md. In rows 2 and 3 the root is fixed by the bottom endpoint, so the certificate applies. For small W the factor 729 would matter. However D(r) ≥ 144R tends to infinity uniformly. Since δ > 1, for large R the inequality 729 ≤ δ^D(r) gives U^(1/(W+D(r))) ≤ δ in those two rows. As β_R tends to λ, every maximizing family is eventually in row 1.

Row 1 stacks already have y < z. Instead of the earlier shell, begin the approach on the axis at 001 and go to the first translated copy by the row 1 path. Every site has y < z, and the cost is a multiple of six. Padding along the axis reaches every sufficiently large multiple of six. With R = floor((6k)^(1/16)), the same list recovery as in GROWTH.md gives

    log C_k ≥ (6k − 31,000 R^8) log β_R = 6k log λ − O(k / log k).

Adding the center to each strict tail gives C_k ≤ a(6k+1), proving the reverse rate bound.

## Concentration

It suffices to consider integer centers since the half-grid fraction decays exponentially. Cut an n-cell shape as in GROWTH.md with fixed R. Call a noncentral component far if x > r throughout or y−x > r throughout, irrespective of the third gap. This property is constant within a component and preserved under root clipping. Every site with y > 2R² lies in a far component, since the two first gaps sum to y. The integer weight of these components thus bounds the total number of original cells beyond that width.

Let F be their combined weight. In the encoding count, use 729 δ^W for each far component and the bound β_R^(W+D(r)) ≤ λ^(W+D(r)) for the others. The metadata are unchanged. For F ≥ εn this gives an extra factor at most

    729^m (δ/λ)^(εn)

relative to the upper encoding estimate with λ in place of β_R. For fixed R the limsup of the logarithm of the encoded count divided by n is therefore at most

    log λ + ε log(δ/λ)
    + (240/R^6 + 720/log R) log λ
    + (R^(−8) + 3/(R log R)) log(729 A),

where A is the metadata factor in GROWTH.md. The last two terms tend to zero as R grows. Choose one fixed R making the displayed bound strictly less than log λ and use W = 2R². This proves the claimed concentration. Connectivity then implies that for each fixed ε > 0 the fraction with even one site of second coordinate larger than εn also decays exponentially, by taking a path from the bounded region to that site.

## Reproduction

Run the following from this directory. The Python scripts require only the standard library. The C++ check uses the unsigned 128-bit integer extension of GCC or Clang.

```sh
python3 side.py
python3 wide.py
g++ -O3 -std=c++17 wide_flood.cpp -o wide_flood
./wide_flood wide.txt
python3 check_half.py
```

The tables are proof witnesses. How they were found does not enter the checks. The side bounds were proposed by numerical fixed-point iteration at a slightly larger value of t, then rounded to integer numerators and tested at the displayed rational weight.
