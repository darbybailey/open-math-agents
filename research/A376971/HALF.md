# Exponential separation of the half-integer centers

For fully symmetric polycubes, let H(n) count the shapes with simultaneous half-integer cell coordinates relative to the center. Then

    H(n) ≤ 729(n+1)³ (1000/879)^(n/2).

By the [separate renewal certificate](RENEWAL.md), a(n) ≥ c(37/25)^(n/6) for all sufficiently large n and some absolute c > 0. Since 37·879³ > 25·1000³, H(n)/a(n) goes to zero exponentially. The same upper bound applies to integer-centered chamber sets with all x positive and coordinates at most n, as a bound on sets of a given mass. This does not cover the x=0 wall in general.

## Proof

Use [chamber coordinates](GROWTH.md), representing half-integer centers by integer indices 0 ≤ x ≤ y ≤ z. Each site has weight t^h where t = 879/1000 and h is half its orbit size. In terms of the two gaps i = y−x and j = z−y, h is 24 when both are positive, 12 when exactly one is positive, and 4 when both vanish. The weight of a whole set is t^(n/2).

Fix one chamber root. For a finite connected set containing it, take a breadth-first spanning tree of the induced unit graph with any fixed tie-breaking. The tree with its edge directions determines the set. Along every branch the depth equals graph distance from the root, even when the chamber is truncated by missing cells.

At a nonroot site record the direction d back to its parent, and p from the parent to the grandparent. At depth one use p=d. No child direction e can equal d. Nor can it equal p. In the latter case the path from the grandparent would have steps −p,−d,p. The grandparent and child are then unit neighbors in the occupied set and their depths cannot differ by three. These two exclusions are sufficient for an upper bound. Drop other restrictions, including collisions between branches and the nonnegativity of x. Retain both gap inequalities.

Index the six directions by −x,+x,+z,−z,+y,−y in order starting at zero. Write bar(e) for the opposite direction. A child has memory (bar(e),d). Cap each gap at 3. For a capped input of 3 test representatives 3 and 4, since one step changes a gap by at most one. Smaller inputs need just the displayed value. For a possible child direction e let B_e be the resulting set of child states. An illegal direction that makes a gap negative is omitted. The memory pairs obey p ≠ bar(d), giving 16·6·5 = 480 states.

The supplied integer table M divided by 10^8 satisfies at every state s

    0 ≤ M(s) ≤ 2,
    t^h(s) ∏_e (1 + max_{u in B_e} M(u)) ≤ M(s).

Here M denotes the scaled values. For any fixed actual site and memory, a direction has at most one actual child location. Hence taking a maximum over possible capped transitions bounds its contribution, even when distinct directions attain their maxima at different actual sites. The product allows independent subtrees in every permitted direction or their absence. Induction on the depth cutoff bounds the total subtree weight by M(s). The root has weight at most one and at most six directions, giving at most 3^6=729. Increasing the depth cutoff covers every finite tree.

There are at most (n+1)³ possible roots in the original chamber box. Summing over them and keeping only the terms of weight t^(n/2) proves the claim. In particular at n=6k the half-grid term in the exact difference formula is exponentially smaller than the even family b(6k) from the growth proof. The remaining term C_k still requires comparison with b(6k).

Run python3 half.py to regenerate the table and check all inequalities by integer cross multiplication. The computation uses upward rounding to find the table. Only the final inequalities matter.
