# All six comparisons in a bounded-width family

Darby Bailey with OpenAI Codex · December 14, 2026

Let b(n) count the shapes of A376971 for which the second largest absolute coordinate of every cell relative to the center is at most 7/2. The largest coordinate is unrestricted. The following finite computation proves that for every n ≥ 62,

    b(n) > b(n−1) if and only if n is divisible by 6.

This theorem concerns a proper subclass. No conclusion for the unrestricted counts follows by subtraction. The verification is an integer calculation with an accompanying mathematical argument, without Lean formalization.

## Transfer graph

Use the signed-permutation chamber in the accompanying README. Index each grid by 0 ≤ x ≤ y ≤ z, adding 1/2 to all three coordinates for the half grid. The restriction is y ≤ 3 on both grids. Every valid shape must meet y = z, necessarily by layer z = 3. Count shapes meeting that mirror first. Use inclusion–exclusion to impose x = 0 (the sign mirror in index coordinates) and x = y. For each grid the four runs allow all sites, exclude the sign mirror, exclude x = y, or exclude both.

A layer is a nonempty subset of the allowed positions in its plane. A state partitions its positions by connectivity through the prefix. Intersect each old component with the new layer. If any intersection is empty its component can never join later cells, so discard that transition. Merge horizontal components in the new layer according to every old component they touch. This accounts exactly for paths through the prefix. Only single-component states can terminate. Empty initial layers are allowed. Once started there are no gaps.

Enumerate prefixes through layer 3, counting earlier terminations separately. Keep only prefixes touching y = z at layer 3 or earlier. After that point geometry and weights no longer change. For reachable state s denote its layer weight by w(s), and let f_s(n) count histories of mass n ending there at height at least 3. There is one transition per admissible next mask. The state specifies its mask. Thus

    f_s(n) = seed_s(n) + sum_{i → s} f_i(n − w(s)).

All w(s) are positive multiples of six. The seed terms come from height 3 and vanish above 343 for the integer grid and 512 for the half grid. Summing over terminal states gives the counts beyond those thresholds. The program checks the exact inclusion–exclusion comparisons through 1296. The unrestricted-mask graph of each grid has 4,176 states and 2,291,947 edges.

## Infinite extension

For n congruent to 3 or 5 modulo six use injective center deletion as in the accompanying README. This preserves the strip restriction.

For the other four residues define (u,v) = (n,n−1) when 6 divides n and (n−1,n) otherwise. We prove b(u) > b(v) beyond 1296. Write I for the all-mask integer-grid counts and X,Y for the integer-grid counts omitting the first and second mirrors individually. Write J for the all-mask half-grid counts. Ignoring positive terms and using the union bound on the two omitted mirrors gives

    b(u) − b(v) ≥ D(n) − X(u) − Y(u) − J(v),   D(n) = I(u) − I(v).

Set K = 1272. For X and Y the componentwise inequalities 2 f_s(n+24) ≤ 7 f_s(n) hold for K−W < n ≤ K, where W is the largest transition weight in the corresponding graph. They propagate forever by the nonnegative recurrence since seeds have ceased. They hold in particular for the totals.

For I let d_s(n) = f_s(u) − f_s(v) and g_s(n) = 2d_s(n+24) − 7d_s(n). Beyond the seeds g obeys the same recurrence as f because subtracting any w(s) preserves the oriented residue pair. The program proves 2D(n+24) ≥ 7D(n) for all n > K on the four relevant residues. Here are details of its finite lower-bound calculation.

* Put W = 294, H = K−W+1, e(n) = floor((n−H)/24). On H ≤ n ≤ K compute the integer floor of g_s(n)/4^e(n).
* Through n = K+720 use the recurrence, summing the previously obtained lower bounds at j = n−w(s) and dividing by 4^(e(n)−e(j)), rounded downward. These are lower bounds for g_s(n)/4^e(n) by induction. Signed right shifts implement floor division in C++20.
* The sum over terminal states is nonnegative for every tested n > K. Every state has a nonnegative bound over the last W indices on the four residues. The exact recurrence now propagates nonnegativity indefinitely.

## Half-grid bound and conclusion

On the all-mask half grid, every transition cost is a multiple of 24 up to 384. Put λ = 7/2. The program finds positive integer prices satisfying

    p_i ≥ 1 + sum_{i → j} p_j λ^(−w(j)/24).

It iterates the right side rounded upward until equality with the rounded vector. A common denominator 7^16 suffices. By induction on a finite horizon, p_i bounds the sum over all continuations, including stopping, weighted by λ raised to minus the appended mass divided by 24. This overcounts by allowing every state to terminate. From each seed of mass m and state i use an upper bound for p_i λ^(−floor(m/24)), rounding up after each division by λ. The sum over all seeds is 289445. It follows that J(v) ≤ 289445 λ^floor(v/24) for v > 512.

For K < n ≤ K+24 on the four residues the final test verifies

    D(n) − X(u) − Y(u) > 289445 λ^floor(v/24)

by rounding down after each division by λ. The left side increases by at least a factor λ every 24 steps, and the right side increases by exactly λ. This proves the strict comparison on those residues for the entire tail.

## Replay

Use GCC with checked signed arithmetic and the 128-bit integer extension. The script exits on failure.

```sh
g++ -O3 -std=c++20 -ftrapv strip.cpp -o check_strip
./check_strip > strip_counts.txt
```

The last run outputs 1,296 counts. The first 210 also agree with a separate connected-set enumeration.
