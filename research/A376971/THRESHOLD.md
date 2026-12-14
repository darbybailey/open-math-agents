# One sufficient inequality for the 6k+1 comparison

Darby Bailey with OpenAI Codex · 14 December 2026

Using the notation of POLES.md, the following implication holds for unrestricted A376971.

    If ρ ≥ 656999 / 1000000, then a(6k) > a(6k+1) for all sufficiently large k.

The lower bound on ρ is **unproved**. The calculation gives a target for an upper bound on the growth rate of strict tails, not an unconditional sign or a finite starting index.

## Exact coefficients through 46

Let E_k count integer chamber shapes of mass 6k ending at an axial site of their highest layer, containing neither 000 nor 001. Let T_k count strict tails of mass 6k ending at such a site, including T_0 = 1. Let q_k count the irreducible members of E_k. Factoring at the first cut gives

    E_k = Σ_{j=1}^k q_j T_(k−j).

The shape below the first cut is still valid, since a y = z contact cannot lie above a cut and the lower axis supplies both other mirrors. The absence of 001 is unchanged by attaching or removing a tail.

The recursive chamber enumeration in axial.cpp selects each connected set by its least site. The first root 000 is skipped. When the least site is 001 the recursion requires y < z and records a strict tail at output index one above its mass. At all other roots it requires the three mirrors and records the mass itself. The axial-top test applies in both cases. Thus positions 6k and 6k+1 in axial.txt give E_k and T_k for 1 ≤ k ≤ 46. No reachable set of these weights has a coordinate beyond 137, by the full shape diameter bound or, for a strict tail, by its at most 46 sites starting at height one. The remaining mirror distances are lower bounds on the number of new steps, each of cost at least six. In the strict-tail run the initial gaps are zero and one and never increase in this pruning statistic.

The file sign.py obtains q_1 through q_46 by triangular subtraction.

## A lower family through 176

Restrict E to x ≤ 1 and y ≤ 5, omitting 111. At each layer cap the **nominal** weight at 25 in units of six. The nominal prices are one at 00z, four on a single side x = 0 or x = y off the axis, and eight elsewhere. These are the true prices when y < z. At y = z reduce the price of a retained site by half when counting mass. The layer cap still uses the nominal prices.

Use the same eleven positions and unrestricted-height transfer graph as wide.py. Each state gives a layer mask with its connectivity partition through the prefix. In the lower family also require the horizontal partition of the first occupied layer to occur in this graph. This additional restriction, if active, only reduces the count. It stays unchanged when taking a first-cut prefix or appending a strict tail. In particular it introduces no error in triangular subtraction.

The C++ transfer permits leading empty layers and starts no later than height five, as a shape must touch y = z. It records that contact through height five. Subsequent layers have only the strict prices. At termination the partition must be connected and the top layer must contain its axis. This last condition ensures the two remaining mirrors. The independent Python transfer uses the graph from wide.py and a different site order.

Write E'_k for these restricted counts. Under factorization at the first cut, the tail has an axial top and the same nominal cap. Its count T'_k is the axial column of wide.txt. The nominal cap is preserved by translation, and the two restrictions on the initial layer and 111 concern only the prefix. Conversely any retained irreducible prefix and any such axial tail concatenate to a retained shape. Therefore

    q'_k = E'_k − Σ_{1 ≤ j < k} q'_j T'_(k−j)

counts a genuine subfamily of the unrestricted irreducibles. In restricted.txt the columns are k, q'_k, E'_k. The checker also verifies q'_k ≤ q_k through 46.

## Sign implication

Form the nonnegative polynomial D from q_k through 46 and q'_k for 47 through 176. Its coefficients are lower bounds for Q_0. Exact rational checks give

    D(656998/1000000) < 1 < D(656999/1000000),
    D(657/1000) > 1.0000425.

If ρ ≥ 656999/1000000, then Q_0(ρ) ≥ D(ρ) > 1. The simple-pole formula in POLES.md identifies the leading coefficient of a(6k) − a(6k+1) as c(Q_0(ρ)−1), with c > 0. This proves the conditional assertion.

## Reproduction

Use Python 3.10 or later and GCC or Clang with the unsigned 128-bit extension. Run in this directory.

```sh
g++ -O3 -std=c++17 axial.cpp -o axial
./axial > axial.replay
cmp axial.replay axial.txt
python3 wide.py
g++ -O3 -std=c++17 wide_flood.cpp -o wide_flood
./wide_flood wide.txt
g++ -O3 -std=c++17 prefix_transfer.cpp -o prefix_transfer
./prefix_transfer wide.txt > restricted.replay
cmp restricted.replay restricted.txt
python3 check_transfer.py
python3 sign.py
```
