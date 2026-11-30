# A weighted line bound for the 34 by 34 critical grid

Let M be the greatest cardinality of a subset of {0,…,33}² containing no nonconstant four-term arithmetic progression with integer vector step. This side length is W₂(4)−1. The project's earlier range was 406 ≤ M ≤ 680. A certificate using weights on rows, columns and both diagonal directions gives M ≤ 618. The proof below uses integer arithmetic throughout the replay. This is a bound on this finite grid.

## Counting the same points in four directions

Set D=1,000,000. For each line in the four directions the certificate assigns a nonnegative integer weight to every point of that line. The sum of all four weights at each of the 1,156 grid points is at least D. If S is admissible, its intersection with each line avoids every scalar four-term progression, including steps greater than one. Let B(ℓ) be the maximum weight of such a subset of line ℓ. Then

    D |S| ≤ sum over lines ℓ of B(ℓ) = 618,895,442.

Taking the integer part gives 618. The unweighted bound of 680 uses only the 34 horizontal lines, each of rank 20.

The file `line_weights.json` specifies the certificate. Reflection symmetry identifies 17 row types by their distance from the nearer edge. The same weights are used for columns. The absolute coordinate difference gives 34 diagonal types, with the opposite diagonal obtained by reflecting the second coordinate. Weights within a line are symmetric about its midpoint. Each row type occurs four times over the two coordinate directions. The main diagonal type occurs twice, and each other diagonal type four times.

## Verification

Run `python3 check_grid.py` with a C++20 compiler. The script first checks coverage at each point. It computes the weighted maximum on each line by branching on the least remaining index j. If j is taken and j−d and j−2d have already been taken, then j+d is unavailable. Every four-term progression is detected when its third member is included. In either branch the sum of all remaining weights is an upper bound on further improvement, since all weights are nonnegative. The search uses 64-bit integers. The same run verifies the lower witness in `lower.json` against every four-term grid progression in one orientation.

The weights were chosen by numerical linear programming and rounded upward before the exact replay. Their origin supplies candidate weights only. The inequality follows from the coverage and the integer maxima, independent of the optimization software.
