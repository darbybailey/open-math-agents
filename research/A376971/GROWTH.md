# A common exponential rate for unrestricted fully symmetric polycubes

Darby Bailey with OpenAI Codex · 14 December 2026

This note concerns [OEIS A376971](https://oeis.org/A376971) and the [Left to Solve question](https://lefttosolve.com/p/oeis-a376971). It uses the signed-permutation chamber, the center deletion of [wzwzwz9394](https://lefttosolve.com/api/desk/board?problem=oeis-a376971&since=1488272), and a reflection idea from our earlier strict-tail argument. The proof below uses no computed coefficients. It has no Lean formalization.

## Theorem

Let a(n) count face-connected n-cell polycubes with full cubic symmetry, up to translation. There is a finite constant λ ≥ 1 such that, as n tends to infinity through **all** positive integers,

    log a(n) = n log λ + O(n / log n).

For even n let b(n) count integer-centered shapes omitting the center and all six nearest axial cells. Then

    log b(n) = n log λ + O(n / log n).

In particular for n congruent to 2 or 4 modulo 6,

    log(a(n) − a(n+1)) = n log λ + O(n / log n).

The proof gives finite upper and lower approximations to λ with an explicit error tending to zero. The approximations can be expensive. The earlier strict-tail lower bound gives λ ≥ (37/25)^(1/6) if that separate finite certificate is used.

A common exponential rate does not determine the signs of the other consecutive differences. The unrestricted conjecture remains open.

## Coordinates and costs

The center is the midpoint of the bounding box. The widths in the three coordinate directions agree by permutation symmetry. Thus the cell centers relative to the center of symmetry lie on the integer grid or its simultaneous half-unit translate. Write orbit representatives as 0 ≤ x ≤ y ≤ z, using nonnegative integer indices on either grid and adding 1/2 to every coordinate on the second grid.

For an integer site p let w(p) be its signed-permutation orbit size. It is the number of distinct coordinate permutations times two to the number of nonzero coordinates. The half-grid cost has the same permutation factor and all three sign choices are active, so it is at least w(p). The sum of w over a set S is W(S), always in actual cell units.

The chamber representation is connected by unit steps for every connected polycube, since absolute values and sorting project paths to paths with possible repetitions. Conversely a connected integer chamber set meeting x = 0, x = y and y = z gives a connected polycube. Its patch meets the three generating reflections, so all its signed-permutation copies connect. Its center is fixed by symmetry. Distinct chamber sets give distinct translation classes.

All indices of a shape of size n lie in [0,n], since a unit-step path in the original shape needs at most n−1 steps. A root and a depth-first traversal of a chamber spanning tree encode the occupied sites with at most 2n steps of six types. Including the grid bit gives limsup a(n)^(1/n) ≤ 36.

## Finite families

Fix an integer R ≥ 2. Put N = R^8, and let R ≤ r < R² be an integer. Consider nonempty connected chamber sets S with at most 6N sites in [0,30N]³, satisfying one of these rows throughout the set.

| d | Conditions | Height function t |
|---|---|---|
| 1 | z−y > r | z |
| 2 | y−x > r and z−y ≤ r | y+z |
| 3 | x > r, y−x ≤ r and z−y ≤ r | x+y+z |

The last d coordinates are called the moving coordinates. Their mutual spread is at most 2r. For each r group the sets by d, W(S), and the lexicographically least bottom and top sites at the minimum and maximum of t. Let U be the size of such a nonempty family and W its common weight. Define

    D(r) = 48(3r + 2),
    β_R = max U^(1/(W + D(r)))

over these families and radii. No translation quotient is taken in U. Every counted set has fixed absolute bottom and top sites. All maxima are finite.

## Stacking a family

Choose an ordered list of q ≥ 1 sets independently from the same family. We will encode all U^q choices. First translate the moving coordinates by T = 100N. In row 1 the largest coordinate stays distinct. In row 2 the last two coordinates stay strictly above x. In row 3 they all stay positive. Thus the translation preserves w.

Each next copy is put in the reverse orientation. More precisely, apply the same isometry used for the current copy to a fresh member of the original family, then reflect its moving coordinates by

    (u_1, …, u_d) ↦ (K−u_d, …, K−u_1).

Let p be the designated top endpoint of the current copy. The new copy has a designated bottom endpoint equal to the image p' of p, because every family member has the same two endpoints before the isometries. Choose K according to the row.

| d | K | Displacement p' − p |
|---|---|---|
| 1 | 2z+1 | (0,0,1) |
| 2 | y+z+1 | (0,1,1) |
| 3 | max(x+z,2y)+1 | (K−z−x,K−2y,K−x−z) |

Here x,y,z are the coordinates of p. For row 3 each increment is between 1 and r+1 because the two successive gaps are at most r, even after their order is reversed. The reflection reverses height order. The entire new copy lies strictly higher than the previous one. Every transformed moving coordinate stays above 30N, since the mean of those coordinates is at least T and their spread stays at most 2r. The other coordinates remain fixed. Reversing the moving gaps preserves the multiplicities of equal coordinates, and every moving coordinate is positive. All costs are therefore preserved.

Join p to p' by incrementing the moving coordinates in the order z, then y, then x as applicable. The steps stay in the chamber because the final coordinates are ordered and the larger coordinate is advanced first. Each step raises t by one. The connector has at most 3r+2 interior sites, of total cost at most D(r). The occupied height intervals of the copies are disjoint and all interior connector sites fall strictly between them. Endpoints, transformations and connector costs are independent of the q choices. Reading each height interval and undoing the isometry recovers the list.

## Attaching a root at every size

Use the fixed chamber core 002, 012, 011, 022, 122, with xyz denoting (x,y,z). It is connected, meets all three mirrors, weighs 78 and omits both 000 and 001. For the bottom endpoint (x,y,z) of the first translated copy, use one of the following paths from 002. A segment between waypoints changes a single coordinate by unit steps.

* Row 1. Increase z along the axis to (0,0,z−1), then go to (0,y,z−1), (x,y,z−1) and (x,y,z).
* Row 2. Go through 003, 013, 023, then (0,2,z), (0,y−1,z), (x,y−1,z) and (x,y,z).
* Row 3. Go through 003, 013, 023, then (0,2,z), (0,y,z) and (x,y,z).

Zero-length segments may be suppressed. These paths stay in the chamber. In row 2 the first fixed coordinate x is strictly below y. All path interiors have height less than the first copy and leave 111 and 222 unused. Together with the core their cost is less than 30,000N, since the endpoint coordinates are at most 130N and each step costs at most 48.

Add zero, one or two sites from the ordered list 111, 222, taking an initial segment. Independently one may add the pair 000, 001. The two choices add 8j+7e cells, j in {0,1,2}, e in {0,1}, and give every residue modulo six. All additions connect to the core or each other. For even target sizes e is zero, so the output is counted by b.

Finally add any desired multiple of six. In row 1 move the entire stack and the horizontal part of its approach upward by one for each extra axial site. This extends the initial straight axis and changes no other weights. In rows 2 and 3 extend the axis at 003 with 004, 005, and so on. The stack has y > 30N and the approach has no axial sites above 003.

Given n sufficiently large, choose

    q = floor((n − 30,000N − 23) / (W + D(r))).

The construction before residue adjustment weighs at most 30,000N + q(W+D(r)). Hence the additions achieve n exactly. Their choice and the padding lengths depend only on n and the family. All list entries are recoverable. This proves a(n) ≥ U^q and, for even n, b(n) ≥ U^q. In particular both counts are positive for all sufficiently large eligible n. Write λ = liminf a(n)^(1/n). We have 1 ≤ β_R ≤ λ for all R.

## Cutting an arbitrary shape

Return to any chamber set of size n in actual cells, on either grid. It has at most n sites. Choose a rooted spanning tree. First split it into subtrees of size at most 6N. Working from the leaves up, detach a subtree when its remaining size reaches N. Each child remaining at that point has fewer than N sites and there are at most six children. Thus there are at most n/N detached subtrees plus a possible final remainder.

At each site consider the gaps x, y−x, z−y. For a given r, call a gap small if at most r. Let c(r) count tree edges across which some gap changes its small/large status. Each gap changes by at most one on any edge, so across all r the sum of c(r) is at most 3n. Since the sum of 1/r for R ≤ r < R² is at least log R, there is a common radius with

    r c(r) ≤ 3n / log R.

Cut those edges as well. Each resulting component has constant small/large pattern. If all gaps are small, the site is among at most (r+1)³ ≤ R^6 possible central sites. Split these central components into singletons. Each noncentral component belongs to one of the three rows above, determined by the last large gap. The numbers m₀ of noncentral pieces and m of all pieces satisfy

    m₀ ≤ 1 + n/N + c(r),
    m  ≤ 1 + n/N + 3n/(R log R) + R^6.

To place a noncentral piece in the finite box, take its tree root and clip each root gap to at most 8N. This defines a new root. Translate the whole piece by its displacement. Any gap varies from its root value by less than 6N, so a clipped gap stays above r and all other gaps are unchanged. In particular the translation preserves the integer costs and the row. The new root has largest index at most 24N, and every site has index at most 30N. A central singleton can instead be encoded directly. Summing integer weights over the noncentral pieces gives at most n, also for the half grid.

## Counting the encodings

Set P = (30N+1)³, K = 3·288N·P² and A = 24(1+K)P². For fixed r there are at most K family labels, since W ≤ 288N. Contract the pieces of the spanning tree to nodes of an ordered rooted tree. There are at most 4^m choices of its shape, by a parentheses encoding. Each node has a family label or a singleton marker. A singleton uses the zero vector as its local site.

For each edge of the contracted tree record the two local endpoints and the unit direction from parent to child in the original coordinates. There are at most 6P² possibilities. Record the absolute root site, its local position, the grid bit, r and m. These data, with the local sets, recover every piece placement by following tree edges. No per-node absolute coordinate is needed.

The number of possible lists of local sets for fixed realized metadata is at most

    ∏ U_i ≤ β_R^(n + D(r) m₀)
          ≤ β_R^(n + 240R²(1+n/N) + 720n/log R).

Here D(r) ≤ 240r. Since m ≤ n, summing the metadata gives

    a(n) ≤ 2(n+1)³ R² n P
           · A^(1 + n/N + 3n/(R log R) + R^6)
           · β_R^(n + 240R²(1+n/N) + 720n/log R).

This is an upper bound because each valid input has at least one such encoding and a given encoding determines at most one input.

## Taking limits

For fixed R let n tend to infinity. The two estimates give

    log β_R ≤ log λ ≤ limsup (log a(n))/n
            ≤ (1 + 240/R^6 + 720/log R) log β_R
              + (R^(−8) + 3/(R log R)) log A.

The gap between the endpoints is O(1/log R), since log β_R ≤ log 36 and log A = O(log R). This proves existence of the common limit and gives finite approximations β_R converging to it.

For the quantitative error take R = floor(n^(1/16)), so N ≤ √n. The displayed finite upper bound gives log a(n) ≤ n log λ + O(n/log n). In the maximizing stacking family W + D(r) ≤ 528N, so q(W+D(r)) ≥ n − 31,000N for large n. The stacking bound and log β_R ≥ log λ − O(1/log R) give the matching lower estimate for log a(n) and for log b(n) at even sizes. The latter has the same upper estimate because b(n) ≤ a(n).

## Consequences for consecutive differences

At odd size n+1 the origin is occupied. Deleting it removes a leaf in the chamber, retaining 001 and hence the first two mirrors. For n congruent to 2 or 4 modulo 6 a body-diagonal site must remain, since all other noncentral orbit sizes are divisible by six. It meets the third mirror. Adding the origin back inverts deletion for every even shape containing 001 with integer center and no origin. Thus b(n) is at most a(n) − a(n+1), which in turn is at most a(n). This proves the gap estimate.

At n=6k with k ≥ 1 the same accounting gives the exact identity

    a(6k) − a(6k+1) = b(6k) + H(6k) − C_k,

where H counts the half-grid shapes and C_k counts connected integer chamber sets containing 001 with y < z and weight 6k. The exceptional sets become connected full shapes on adding the origin. Every other odd shape corresponds to an even integer shape containing 001. Consequently, if limsup C_k^(1/(6k)) < λ, then the desired sign is strict for every sufficiently large k. The sharper [side estimate](SIDE.md) proves that these rates are equal. The sign therefore requires finer information.
