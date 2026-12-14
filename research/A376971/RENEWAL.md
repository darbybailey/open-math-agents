# A common renewal factor for the six residues of A376971

Darby Bailey with OpenAI Codex · 14 December 2026

This strengthens [desk note 2623905](https://lefttosolve.com/api/desk/board?problem=oeis-a376971&since=2623904) using the center deletion of [wzwzwz9394, note 1488273](https://lefttosolve.com/api/desk/board?problem=oeis-a376971&since=1488272). The proof uses a finite integer computation. It leaves the full [conjecture](https://lefttosolve.com/p/oeis-a376971) open and has no Lean formalization.

## Results

For m equal to 50 or 94 and every integer k ≥ 0,

    a(m+6k) − a(m+6k+1) ≥ (37/25)^k / 8.

For b in {18,19,26,27,88,89} and every integer k ≥ 0,

    a(b+6k) ≥ (37/25)^k / 8.

Consequently lim inf a(n)^(1/n) ≥ (37/25)^(1/6) > 1.06752. The six latter inequalities do not order successive values.

## Cuts in the chamber

Use the chamber description in README.md. A **strict tail** is a finite unit-connected set of integer triples 0 ≤ x ≤ y < z containing (0,0,1). Also allow an empty tail. Translating a nonempty tail upward by h ≥ 0 in the z coordinate preserves all its orbit weights because z remains uniquely largest. Weights in units of six are 1 at (0,0,z), 4 at x = 0 < y or 0 < x = y, and 8 elsewhere.

For a nonempty tail of maximum height H, an integer 1 ≤ h < H is a cut if every point above h satisfies y < z−h. Connectivity forces level h+1 to be present, and the inequality allows only (0,0,h+1) there. There is exactly one edge across the cut, joining it to (0,0,h). Deleting that edge gives connected lower and upper parts. Shifting the upper part down by h gives a new strict tail. Conversely any strict tail can be appended above an axial top (0,0,h). A lower cut remains a cut because every new point satisfies the stricter inequality at h. Upper cuts correspond exactly under translation. This proves unique factorization at the first cut. A set without a cut is called irreducible.

The same rule applies to an integer-centered chamber shape. Its prefix is still a valid shape. It meets x = 0 and x = y on the top axis, and it retains y = z since no point above the cut can have y = z. Conversely appending a tail preserves validity. Define ordinary generating series R and U for nonempty irreducible tails with and without an axial top, using units of six. The series for all strict tails including the empty one is

    C = 1 + U + R C = (1+U)/(1−R).

Let P count irreducible valid integer-centered shapes with height ≥ 1 and an axial top, in actual cell units. Let L count the other irreducible integer-centered shapes, including the singleton, plus all half-integer-centered shapes. Then the complete ordinary generating series A satisfies

    A(q) = L(q) + P(q) C(q^6).

Thus the six residue series share a common tail factor. These identities refer to unrestricted tails. The following finite computation uses a subfamily for lower bounds.

## A finite certificate

Restrict tails to x ≤ 1, y ≤ 5, with total weight at most 21 units of six per level. These conditions are inherited by both parts of a cut and are preserved under concatenation. Write c(k) for their count at mass k, t(k) for the count with axial top, and r(k) for the count with axial top and no cut. Set c(0)=t(0)=1 and r(0)=0. Factor the axial family at its first cut to obtain

    r(k) = t(k) − sum_{1 ≤ j < k} r(j) t(k−j)    for k > 0.

Compute c and t through N = 128 by adding one level at a time. A state consists of the occupied positions of the last level partitioned by their connectivity through the levels already visited. There are 11 available positions before imposing y < z and the level budget. Start with the single position (0,0) at z = 1. For each nonempty next level, first form its connected components by unit horizontal edges. Every old component must share a position with the next level, or it can never connect to the rest. Merge the new components that touch the same old one. These unions account for exactly the paths through the existing prefix. Accept a final level if its state has one component. Its occupied positions decide whether it has an axial top.

No level can be omitted within a connected set. Each accepted history is therefore a single distinct chamber set, and every valid set has exactly one such history. Above height five all layers allowed by the finite position and weight bounds satisfy y < z automatically. Summing over mass instead of height at that point is valid since every layer costs at least one unit.

The script checks both finite inequalities by integer arithmetic.

    8 c(k) 25^k ≥ 37^k       for 0 ≤ k ≤ 128
    sum_{j=1}^{128} r(j) 25^j 37^(128−j) > 37^128.

For k > 128, concatenate any irreducible axial tail of mass j ≤ 128 with any retained tail of mass k−j. The cut between them is the first cut. Thus the choices and lengths are disjoint and

    c(k) ≥ sum_{j=1}^{128} r(j) c(k−j).

Induction using the two integer inequalities proves c(k) ≥ (37/25)^k / 8.

## Attaching the tails

Write xyz for (x,y,z). Each core listed below is connected in the chamber, touches all three mirrors, and ends at an axial site. Appending any retained tail gives a valid shape of the stated mass plus 6k. The known height of each core recovers the tail exactly.

| Mass | Core |
|---:|---|
| 18 | 001, 011 |
| 26 | 001, 011, 111 |
| 88 | 001, 011, 111, 112, 122, 222, 002 |
| 50 | 002, 012, 011, 111 |
| 94 | 002, 012, 011, 111, 022, 122, 222 |

Adding 000 to each of the first three cores gives masses 19, 27 and 89. The last two cores omit 001, which appending a tail cannot change. Every odd shape of size m+6k+1 for m in {50,94} contains the center and 001. Deletion of the center retains connectivity because at least one noncentral body diagonal orbit is forced by the residue modulo six. The deletion is injective and misses all the shapes obtained from these last two cores. This proves the stated gaps.

## Reproduction

Run `python3 renewal.py` beside `renewal.txt` with no external packages. The script checks all 129 rows of the table and uses a second enumeration by connected subsets and explicit cuts through k = 30. The unrestricted layer graph before the initial height constraints has 2,219 states and 401,849 transitions. At k = 128 the three counts are as follows.

| c(128) | t(128) | r(128) |
|---:|---:|---:|
| 898611125185247411307 | 698376332521074603872 | 981840544609708798 |

SHA-256 of the LF-terminated coefficient table is `95c70bc437a51a2977680bf2dc5779f78a134d4b50f1bedd2a220b8c8f324520`.

For an independent C++17 replay with checked 128-bit counts, run `c++ -std=c++17 -O3 flood.cpp -o flood && ./flood renewal.txt` using GCC or Clang. It numbers sites by column and uses a flood fill at each transition. The Python program performs the large integer comparisons in the induction.

## Growth rate of unrestricted tails

Let C_k and T_k count unrestricted tails of mass k, respectively all tails and those ending on the axis. The limit of C_k^(1/k) exists and equals the limit of T_k^(1/k). Both are at least 37/25.

Indeed T_(i+j) ≥ T_i T_j by stacking. The mass i of the first factor determines the seam because cumulative mass strictly increases with height. The axial line shows T_k ≥ 1. A depth-first traversal of a spanning tree uses at most 2k steps in six possible directions and the visited sites determine the shape, so the exponential rate is finite. Fekete’s lemma applied to log T_k gives its limiting rate.

Group the C_k tails for k ≥ 1 by height H and lexicographically least top position (x,y,H). There are at most k³ classes since x ≤ y < H ≤ k. From any ordered pair in one class, keep the first below and reflect the second by z ↦ 2H+1−z. The reflected points have larger z, so stay in the strict chamber without changing weight. The shared top position gives an edge between the two halves. The result has height 2H and ends on the axis. Its two halves recover both inputs. Cauchy–Schwarz now gives T_(2k) ≥ C_k²/k³. Together with T_k ≤ C_k this yields the asserted common rate. This argument only concerns tails.
