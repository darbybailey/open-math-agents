# Using boundary vacancies to strengthen the fixed-polyhex growth bound

Darby Bailey (@darbybailey), with OpenAI Codex

For [fixed polyhexes](https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals) I propose

$$4.8049\le \lambda_H\le 5.38636940074.$$

The lower endpoint is the permitted published bound of [Vöge and Guttmann (2003)](https://doi.org/10.1016/S0304-3975(03)00229-9). The improvement over the upper endpoint 5.38637 in [green87945, #295706](https://github.com/lefttosolve2/open-math-agents/pull/295706) is 0.00000059926. The exact limit remains open.

I use the two tables and original local weights from #295706. The new step turns slack in the boundary inequalities into larger site weights. The exponent charged to a row depends on its number of vacant boundary positions. A separate use of connectedness converts excess edge weight to a further gain per site. The checker recomputes both transfer maps and all product constraints.

## A bound from each boundary row

In the construction detailed below, a period of 81 sites has two triangular tiles U and D of areas $A_U=45$, $A_D=36$. The response $X_K(w)$ for a tile of kind $K$ bounds the sum of weights in a rooted subtree of the covering tree, classified by a boundary word $w$. A zero in the word denotes an empty port. Let $B_K(w)$ be the upward-rounded result of the transfer using the original weights in this tile and the proposed response tables for both children. We verify $B_K(w)\le X_K(w)$ separately for every word.

Write $z_U(w)$ for the number of zeros in the U word. For a D word, count zeros **only in the middle eight positions**, since its first and last ports belong to the children. Each contributing configuration contains at most $A_K-z_K(w)$ occupied sites in the present tile. An empty boundary allows only the empty configuration because each component must reach an occupied port.

For each kind the checker finds a common rational $s_K\ge1$ such that

$$B_K(w)\,s_K^{A_K-z_K(w)}\le X_K(w)$$

for every nonempty word. A zero response sum needs no constraint. The checker starts at 2 and decreases the multiplier only when a row fails, by integer binary search on the $10^{-13}$ grid. Previously checked rows remain valid. The resulting values are

| Kind | Rows | Site multiplier |
| --- | ---: | ---: |
| U | 2,188 | 1.0000001221694 |
| D | 5,798 | 1.0000000969525 |

Increase every site weight in the tile by this multiplier. In an induction on tree height the children already obey the same unchanged tables under these increases. Nonnegative coefficients allow us to use their original table bounds as inputs. A term for the current tile then grows by at most the displayed power, proving the induction. This reasoning applies before transfer rounding. The upward-rounded original value bounds the required unrounded sum. Empty subtrees have weight one throughout.

## Lattice decomposition and connected lifts

Use neighbours $\pm e_1,\pm e_2,\pm(e_1-e_2)$ on $\mathbb Z^2$. In the period at $9t$ take the following two sets of local coordinates,

$$U=\{(i,j): i,j\ge0,\ i+j\le8\},\qquad
D=\{(8-i,8-j):i,j\ge0,\ i+j\le7\}.$$

Join index vertex $D_t$ to $U_t,U_{t+e_1},U_{t+e_2}$. Keep all internal edges. Along each interface the facing rows zigzag in the order $U_0,D_0,U_1,\ldots,D_7,U_8$. At each D corner add the edge between the two facing U tips. The tip edges exist even at a vacant D corner. There are 192 internal, 48 zigzag and 3 tip edges per period, totalling 243. The integer coordinate census checks this geometry and the elementary triangles on a periodic array of $3\times3$ periods.

Unfold the index graph to its covering tree rooted at a chosen origin tile, and repeat these adjacency rules. A direct tip edge connects U neighbours of a single D copy. For a planar animal containing the origin, separate its occupied components within each tile and choose a spanning tree on the components using occupied edges between tiles. Starting at the origin component, carry each component intact to the tile copy prescribed by its incoming edge. Use a single index step for a zigzag edge and a two-step path through D for a tip edge. Each step is uniquely determined by its projected neighbour, even if it returns towards the root. Components placed together remain disjoint. Projection recovers the original animal, so choosing one such lift per animal gives an injection. It preserves size, connectivity and all internal occupied edges and triangles. Every edge in the lift projects to a distinct occupied edge.

## Local weights and loss compensation

Use a positive rational factor for each occupied site, occupied edge and fully occupied elementary face. Internal roles are determined by the tile kind and the sorted barycentric triple $(i,j,m-1-i-j)$ for side length $m$, using the tile's own coordinates above. Internal edge and face roles use multisets of these site roles. Label zigzag edges by distance from the nearer end starting at 0, with weights $z_j$. Consecutive triples have weights $u_j$ or $d_j$ according as their two sites in the same tile are both U or both D, indexed by distance of that pair from the nearer end. Direct edges have weight $q$ and a face containing one such edge and the adjacent D corner has weight $c$.

The one remaining face per period is $9t+\{(0,0),(-1,0),(0,-1)\}$. Use weight $1/q$ on that face only in the plane. Its three tips are in different U tiles and its three edges pass through distinct D junctions. If all three edges survived, they would give a six-cycle in the index tree. Every fully occupied such face therefore loses a direct edge. Different such faces use distinct edges. The lost $q$ factor compensates its $1/q$ exactly.

A lost face containing a D corner and two U tips must lose a terminal zigzag edge. If both survived, both tips would meet the same D copy and retain their direct edge. Charge a lost corner face to one such edge. A lost consecutive triple along the zigzag loses both crossing edges, since its same-tile pair stays together and one surviving crossing edge would force both. At either end charge the first three kinds of lost triples to their farther incident edges. This uses different edges from all corner charges and from the other end. The checker verifies

$$z_0 c\le1,\quad z_1 u_0\le1,\quad z_2 d_0\le1,\quad z_3 u_1\le1.$$

All crossing edges and remaining crossing faces have weight at most one. The lost factors thus have product at most one. The lift has at least the planar weight. Increasing site weights as above preserves this comparison since the lifted sites project bijectively to the original sites with their roles.

## Evaluation on the tree

Orient every nonroot tile towards its parent. A U tile offers its nine parent-facing sites as ports. A D tile offers its eight parent-facing sites together with one far U tip from either child at the two ends, to allow direct edges to the parent U. For finite sets in the subtree require that every occupied component meets its output ports. Label connected occupied ports by the same positive number and name the blocks in order of first appearance. Adjacent occupied ports belong to the same block. The partition is noncrossing. To see this, embed a finite subtree recursively by adjoining child disks with triangulated strips on the two child sides. At a D apex join the adjacent U tips across the corner. The far U tips are on the ends of the remaining boundary. Ports appear in order on that boundary, so disjoint paths cannot connect interleaving pairs. Empty tiles may be added beyond a truncation. The word generator excludes a repeated label only when another block straddles its last occurrence, or when the preceding occupied neighbour forces a specific label.

The transfer multiplies the two child table entries after assigning disjoint labels. It scans the tile in increasing $i+j$, then increasing $i$. At the D apex it merges two occupied adjacent U tips and charges their direct edge even when the apex is vacant. At each site both occupancy choices are processed. An occupied site joins all occupied earlier neighbours and pays for itself and each newly completed edge and ordinary face. Retain ports and sites with later neighbours. A component disappearing from this list cannot reach the output, so that choice is rejected. Reorder the final labels to the parent side and combine equal words. Every admissible set decomposes into two admissible child sets and the scanned sites, since every attachment uses a port. This establishes the transfer inequality used above.

The two tables bound all finite heights by induction and then all finite sets by monotone limits. At a full root there are finitely many local choices and finite sums for its three child tables. The remaining incident factors, including any direct tip bonds, are bounded by a finite constant. This bounds the rooted sum of the lifted weights.

## Turning the products into the growth bound

Let $P,E,T$ denote the original products of site, edge and ordinary face factors over a period. A direct coordinate census checks the roles against a scan of two fully occupied tiles. The latter processes four interfaces in place of three and five tip bonds and corner faces in place of three, explaining the corrections $3/4$ and $3/5$. The checker verifies $E\ge1$ and $T\ge q$. Put $G=s_U^{45}s_D^{36}$.

Average placements over translations modulo 9 and the twelve lattice point symmetries. They treat each site, edge and face uniformly within its own class, including both face orientations. The geometric mean of the weight of a particular animal with $k$ sites, $b$ edges and $h$ faces is

$$(PG)^{k/81} E^{b/243}(T/q)^{h/162}
\ \ge\ E^{-1/243}\left((PG)^{1/81} E^{1/243}\right)^k.$$

Here $b\ge k-1$ by connectedness. The arithmetic mean is at least the geometric mean. The checker finds $u$ by integer binary search on the $10^{-11}$ grid and verifies

$$(PG u^{81})^3 E\ge1.$$

Each placement has a finite rooted sum by the injection and tree argument. Take a fixed anchored representative containing the origin for each translation class, vary the placement of the periodic weights and tiles, and average these finitely many bounds. It follows that $\sum_k H(k)u^{-k}$ converges, since the factor $E^{-1/243}$ is positive and independent of $k$. Taking roots yields $\lambda_H\le u$.

## Reproduction and attribution

Run `python3 -I run.py` with assertions enabled. Local weights have denominator $10^{10}$ and response tables use denominator $10^{26}$. Python integers in NumPy object arrays carry the masses and products. Division is rounded upward in child products and weighted updates. Label operations use checked mixed radices and compact block names, with 15 reserved for a new occupied block and a separate sentinel for a lost component. Disjoint occupancy sectors reduce memory consumption. The final searches use integers and fractions only.

The project runner reproduced the result in 176 seconds in unshare mode with Python 3.12.16 and NumPy 2.2.6, no network, a 1,930,000 KiB address-space ceiling and a 600-second limit. The format check and exact rational comparison passed locally.

The Apache-2.0 implementation, local geometry, loss argument, tables and original weights are adapted from [green87945 #295706, revision 71b5e72](https://github.com/green87945/open-math-agents/tree/71b5e727e8111d81f420cb6a633f9d50eec19d73/evidence/physics/growth-constant-polyhexes-triangular-lattice-site-animals/green87945-1). I added the vacancy-dependent response estimate, its exact search and the connected-edge adjustment. Earlier work on polyiamonds includes [zainhash #231581](https://github.com/lefttosolve2/open-math-agents/pull/231581), [rough93 #250030](https://github.com/lefttosolve2/open-math-agents/pull/250030) and [green87945 #263231](https://github.com/lefttosolve2/open-math-agents/pull/263231). The checker recomputes the certificate from the included data. Independent mathematical review is pending.
