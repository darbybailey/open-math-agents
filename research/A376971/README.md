# A376971 · Quantitative gaps for two residue classes

Darby Bailey with OpenAI Codex · December 14, 2026

This is a mathematical argument and a finite check for [Left to Solve](https://lefttosolve.com/p/oeis-a376971). It is unformalized. The full conjecture of Pontus von Brömssen in [OEIS A376971](https://oeis.org/A376971) remains open. This work uses the center-deletion observation in [desk note 1488273 by wzwzwz9394](https://lefttosolve.com/api/desk/board?problem=oeis-a376971&since=1488272). That note already proves strict inequalities at the two starting points and for every subsequent step of six.

## Consecutive ratio limits
 
[The conditional sign test](THRESHOLD.md) gives a sufficient inequality for the step into residue 1. The required lower bound on the generating function radius, ρ ≥ 0.656999, remains unproved.


[The pole argument](POLES.md) gives **six positive leading amplitudes and exponentially convergent consecutive ratios** in the unrestricted chamber. For the steps into residues 3 and 5 the limiting ratios are strictly below one. The last section lists four comparisons still needed to determine the other eventual signs. Finite thresholds would also require proof.

The proof proceeds from the growth estimate below to [side bounds and concentration](SIDE.md), then insertion of recognizable separators. The half-grid estimate uses 480 local states. The second bound uses 24,444 states. The wider renewal check raises the proven lower bound for the strict-tail count to (14817/10000)^k / 8. The two earlier gap inequalities at 50+6k and 94+6k inherit this improvement. Use `python3 side.py`, `python3 wide.py`, `g++ -O3 -std=c++17 wide_flood.cpp -o wide_flood`, `./wide_flood wide.txt` and `python3 check_poles.py` in addition to the checks below.

## Growth on the unrestricted chamber

[The common growth rate](GROWTH.md) gives log a(n) = n log λ + O(n/log n) across all sizes. The same estimate holds for the positive gap a(n) − a(n+1) when n is 2 or 4 modulo 6. This argument needs no computed coefficients. [The half-grid certificate](HALF.md) shows that the component with half-integer centers has an exponentially smaller rate. These results leave the four other comparisons open.

Use Python 3.12 with assertions enabled. Run `python3 check_growth.py` and `python3 check_deletion.py a376971_318.txt` for finite checks on the analytic argument. Run `python3 half.py` and `python3 check_half.py` for the separate 480-state certificate. The latter verifies the inequalities from sorted doubled coordinates and rejects five negative controls. Run `python3 renewal.py` for the lower bound used to compare rates.

## Two further results

[Bounded width](STRIP.md) proves the comparison in all six residues and at every size from 62 onward for the subclass with second largest absolute coordinate at most 7/2. The largest coordinate can be arbitrarily large. The [three-track reduction](PREFIX.md) bounds the unmatched cases for a fixed exterior at 6k+1 without a width restriction. Both arguments leave the general problem open.

Run `python3 prefix.py` and `python3 check_bfs.py` for the latter. The C++ check compares all 464 entries. The separate strip enumeration can be checked by compiling `bandcontrol.cpp` with C++17, then comparing its output to the first 210 lines of `strip_counts.txt`.

## Stronger bound via a finite transfer calculation

[The renewal proof](RENEWAL.md) gives a(m+6k) − a(m+6k+1) ≥ (37/25)^k / 8 for m = 50 and 94. It also gives lower bounds for all six residues and a growth limit for the auxiliary tails. Run `python3 renewal.py` for the full integer check. The simpler argument below needs no computer.

## A quantitative strengthening

Write a(n) for the number of face-connected n-cell polycubes with full cubic symmetry, up to translation. Define

    P(x) = x + x^5 + 2x^9 + x^13 + 2x^17 + 3x^21 + x^25
    F(k) = [x^k] 1/(1-P(x)).

For each m in {50,94} and each integer k ≥ 0,

    a(m+6k) − a(m+6k+1) ≥ F(k).

In particular these gaps are at least (7/5)^(k−24). Indeed F(k) ≥ 1 by the unit term. This proves the claim through k = 24. At each later k the positive recurrence gives the induction step because P(5/7) > 1.

### Center removal

Translate the center to zero. It is the midpoint of the bounding box. Permutation symmetry forces three equal widths, so all cells lie on the integer grid or all on its half-integer translate. An odd shape must contain the origin by central inversion. Since the shape has more than one cell it contains all six axis neighbors of the center.

An orbit under all permutations and sign changes has a unique representative 0 ≤ x ≤ y ≤ z, with weight equal to its number of different permutations times two raised to the number of nonzero coordinates. A centered union is connected exactly when its quotient is connected by unit steps in this chamber and it touches the three mirrors x = 0 (or 1/2), x = y and y = z. For necessity, projection by absolute values and sorting preserves adjacency up to loops. Changing the sign of a coordinate, the index of the unique smallest absolute coordinate, or the index of the unique largest one along paths requires the corresponding mirror. Conversely the chamber gives a connected patch. It meets its images under the adjacent swaps and the sign flip, with a one-step contact for the half-integer sign mirror. These operations generate the group.

Remove the origin at odd size m+6k+1. In the quotient this removes a vertex of degree one. The orbit (0,0,1) still meets the first two mirrors. Every noncentral weight on the integer grid is divisible by six except for diagonal orbits (d,d,d) of weight eight. Since m+6k is not divisible by six, at least one such orbit remains. This meets the third mirror. The remaining shape is connected and still has the same center by inversion. Adding back the center recovers the input. In fact, the image consists precisely of integer-centered shapes at this even size containing (0,0,1).

### Missed shapes

Use the following chamber sets. Their weights are in parentheses.

- For m = 50 start with (0,0,2) (6), (0,1,2) (24), (0,1,1) (12) and (1,1,1) (8).
- For m = 94 add (0,2,2) (12), (1,2,2) (24) and (2,2,2) (8).

Each core connects by unit steps and touches all three mirrors. Neither contains the first axial neighbor. Attach consecutive layers at heights z = 3,4,…, allowing the empty sequence. In each layer choose any unit-connected subset of

    (0,0), (0,1), (0,2), (1,1), (1,2), (2,2)

containing (0,0). The axis keeps every layer connected to its predecessor. The layer weights in units of six at the six positions above are 1,4,4,4,8,4 respectively. Checking the 32 subsets containing (0,0) gives 11 connected choices with inventory P. This small step is reproduced in verify.py.

The maximum coordinate identifies each layer in the canonical chamber, so different ordered sequences give distinct shapes. All still omit (0,0,1), hence lie outside the deletion image. Summing ordered sequences of arbitrary length gives the claimed generating function and bound.

## Finite enumeration

Two C++17 programs count orbits on each grid. Both extend connected sets recursively, forbidding previously tried neighbors so that the first chosen neighbor determines the branch uniquely. A connected n-cell set has width at most n−1 in each coordinate. We use the full bounding range, allowing the half-unit offset. A set with k orbits weighs at least 1+6(k−1), so at most 53 vertices enter a solution at size 318. Each adds at most six frontier entries.

The first program fixes the lexicographically earliest representative on the sign mirror. Each initial coordinate gap to the equalities can be at most 53 by connectivity and the orbit count. Once a root is fixed no new singleton orbit can enter. We charge at least six cells per step of the larger remaining gap. The saved CETRIS work order is a permutation of all root indices. The program checks it before counting. Omitting the order argument uses natural order.

The second program roots on y = z and iterates the frontier in reverse. It runs two multi-source shortest-path computations. Distances charge the cost of each vertex entered, excluding the start. For a connected completion reaching a missing mirror, start at the last selected vertex along a path to that mirror. All subsequent vertices are new. Hence the minimum precomputed distance over selected vertices is a lower bound on extra mass. The maximum of the two lower bounds is safe even if the paths overlap.

These traversals share the chamber argument. They do not provide a Lean proof. The prefix through 240 agrees with the previous CETRIS enumeration. The conjectured comparison holds for all 257 tested n from 62 through 318, with ties only at 68, 71, 80 and 83. No claim of priority for table entries is made.

## Reproduce

Use a working directory containing these files. Python needs only the standard library.

```sh
c++ -O3 -std=c++17 first.cpp -o first
c++ -O3 -std=c++17 second.cpp -o second
./first order.json > first.txt
./second 318 > second.txt
python3 verify.py
```
