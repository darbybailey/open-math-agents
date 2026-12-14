# A three-track reduction for A376971 at 6k + 1

Darby Bailey with OpenAI Codex · 14 December 2026

This argument uses the deletion observation of [wzwzwz9394, desk 1488273](https://lefttosolve.com/api/desk/board?problem=oeis-a376971&since=1488272). It gives a partial injection and a finite list of possible deficits for the [open problem](https://lefttosolve.com/p/oeis-a376971). The prefix comparison uses integer enumeration. No Lean proof is claimed.

## Result

After center removal, only odd shapes avoiding the mirror y = z can cause a deficit. Group those shapes by the normalized exterior defined below. For each fixed exterior and weight, one can assign distinct even shapes of the same weight to all but **at most four** of the odd shapes. The assignment misses none when the prefix weighs at least 15 units (90 cells). For a fixed exterior there are at most 24 exceptions summed over all weights.

The number of exteriors grows. A uniform bound per exterior does not give a constant bound on the total discrepancy. The remaining comparison is open.

## Geometry

Work in the integer chamber 0 ≤ x ≤ y ≤ z. A site denotes its entire orbit under signed permutations. The centered shape is determined by the sites because the center is the midpoint of the bounding box. An odd symmetric shape has integer center and includes the origin by inversion. A chamber set represents a connected shape exactly when it is connected by unit steps and meets x = 0, x = y and y = z. Indeed, absolute values and sorting project paths into the chamber. Crossing between opposite signs or changing the index of a unique smallest or largest absolute coordinate forces the corresponding equality. Conversely, the three generating reflections join a connected chamber patch to its reflected copies along these mirrors.

At size 6k + 1 with k ≥ 11, delete the origin. This removes a chamber leaf and leaves (0,0,1), written 001. Any remainder meeting y = z is already connected in space. These outputs are distinct and contain 001. A remaining source therefore has strict y < z, contains 001, and is connected in the chamber. It contains 002 because that is the only other strict neighbor of 001. The new even outputs below all omit 001, so the two assignments are disjoint.

Use units of six cells. Without the origin or body diagonals the integer chamber weights are 1 on 00z, 2 on (0,y,y) for y > 0, 4 at the other sites on a single mirror, and 8 elsewhere.

## Normalize the exterior

If any site has y ≥ 2 let h be the minimum of z − y over those sites. Thus h ≥ 1. Cut just after height h + 1. The prefix consists of 001 followed by nonempty layers, each a subset of the three tracks

    A = (0,0,z),  B = (0,1,z),  C = (1,1,z).

Their weights are 1, 4 and 4. The exterior consists of all subsequent sites, with h subtracted from z. Its minimum z is 2 by connectivity. Among sites with y ≥ 2 its minimum z − y is zero. It is a normalized record only. Its weight always refers to its strict placement, obtained by adding any positive h to z. If there is no y ≥ 2, take the whole set as prefix and regard the exterior as empty.

Every component of a nonempty exterior reaches a track at its lowest level, since it must attach to the prefix. Record the occupied tracks and the partition induced on them by connectivity in the exterior. Encode absence by 0 and otherwise use the smallest index of the tracks in that component, numbering A, B, C by 1, 2, 3. Adjacent occupied tracks connect. The eight possible codes are

    003  020  022  100  101  103  110  111.

Use the same codes at the top of a prefix. Every component must reach a top track. Two codes are compatible if the graph on their components, joined at matching occupied tracks, is connected. For an empty exterior the prefix itself must be connected.

## Replacement prefixes

The source starts at heights 1 and 2 with 001 and a subset of A, B, C containing A. For replacements, enumerate two disjoint starts.

- Through height 2, allow any chamber subset meeting y = z.
- Through height 3, allow any chamber subset meeting y = z at height 3.

In both starts omit 001, the origin and all body diagonals. Require each component to meet a top track. In all three families append zero or more nonempty three-track layers, retaining this component condition after each step. In the replacement families require x = 0 and x = y to have been met by the end. A replacement ending at height H takes the same normalized exterior, adding H − 1 to its z coordinates. This restores strict inequality there, preserves all exterior costs and matches track edges across the cut. Extra cross-cut edges are harmless. Compatible codes therefore give a connected even shape.

The assignment is injective whenever we pair different sources to different replacements of equal prefix weight in each fixed exterior. To recover the exterior from a replacement, detect whether there is a height-3 mirror y = z. If yes, ignore heights through 3 in the next operation, otherwise ignore heights through 2. Among later sites with y ≥ 2, the least z − y is precisely H − 1. If there are no such sites, the exterior is empty. Consequently the cut and the replacement prefix are recoverable. Lexicographic pairing within each group suffices, with any surplus unused.

## Finite verification and the remaining inequality

Run `python3 prefix.py` with assertions enabled. The expected report is in `prefix.txt`. The program enumerates the three starts, then updates connectivity by joining matching tracks and joining adjacent occupied tracks in the new layer. A component disappearing before the last layer could never connect again and is rejected. Two flags remember the first two mirrors.

For every code the number of replacements meeting both flags is at least the source count at each weight 20 through 28. The increments lie in {1,4,5,8,9}. All source starts have weight at most 10 and already have both flags. Thereafter the same nonnegative transfer propagates both counts, with potentially additional replacements. Induction therefore gives the statewise inequality from 20 onward. Summing over all compatible codes for each exterior gives the comparison from 15 onward, including weights 15 through 19 checked separately.

For exterior code v let d(v,w) be the positive part of the compatible source count minus the compatible replacement count at prefix weight w. The full nonzero table appears in `prefix.txt`. Let B(v,j) count distinct normalized exteriors of strict weight j and code v. For the empty exterior use code `end` and weight zero. With negative weights counted as zero, the resulting bound is

    a(6k + 1) − a(6k) ≤ Σ_v Σ_{w=2}^{14} d(v,w) B(v,k−w).

Each d(v,w) is at most four, and its sum over w for any fixed v is at most 24. This discards all surplus replacement prefixes and all other even shapes. Resolving the 6k + 1 case requires controlling the deficits against such surplus, or a different argument.
