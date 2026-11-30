# Erdős problem 169 — two finite lower bounds and a Fourier criterion

This checkpoint continues Darby Bailey McDonough's reciprocal-sum project with AI assistance. Write f(k) for the supremum of reciprocal sums of sets of positive integers containing no nonconstant arithmetic progression of length k.

| k | Previous project floor | New strict lower bound |
|---:|---:|---:|
| 5 | 7.87231661595905470380730292572720 | **7.87231667253636738264028637519856** |
| 7 | 13.49761344113912418802728920803509 | **13.49762075067676105049629143317827** |

The five-term construction keeps more of the vectors near the accepted squared-radius thresholds in 156 blocks. A choice of shift modulo three increases the guaranteed harmonic mass in 31 of the 32 rows examined at this finer level. The more closely spaced outer copies use a 128-digit index set. See [the five-term proof and replay](f5/README.md).

The seven-term construction uses a 92-digit head and 150 blocks. A row excludes the finite list of positively curved quadratic traces in its permitted radius quotients. This allows it to keep more vectors in heavily populated parts of the radius distribution. Two computations agree exactly on the inner cardinality floor and maximum enclosing endpoint. They give harmonic floors of 13.49762075067676105049629143317827 and 13.49762075142149610366021452521819. See [the seven-term proof](f7/Proof.md).

Both decimal conclusions are constructive lower bounds. Shift choices can be specified by taking the first maximizer in each finite search. The inner counts and harmonic estimates are checked by integer and rational arithmetic. The comparison is with the project's pinned predecessor. Historical priority has not been assessed. [Earlier constructions](https://github.com/darbybailey/open-math-agents/tree/8be3c7aee4c8d2ca4f6a26b2488f991016a7c6ec/erdos169-reciprocal-bounds/bridge/)

## A criterion for growing k

For a two-coloring of the critical interval [1,W₂(k)−1] avoiding monochromatic k-term progressions, let L be the maximum absolute normalized Fourier coefficient of its sign sequence over all real frequencies. The manuscript derives

    f(k)/log W₂(k) ≥ 1 + (π/4)L − o(1).

It uses the project's earlier transfer from a biased arithmetic progression and a division into equidistributed and near-rational frequency cases. If the lower limit of L along a sequence is at least 6/(5π), the lower limit of the ratio on that sequence is at least two. The proof does not establish such Fourier peaks for large k. The full divergence remains open. [Proof and definitions](Fourier_bias.md) · [Problem statement](https://www.erdosproblems.com/169)

The six-term case provides an exact finite test. Among all 3,552 classified critical colorings of length 1,131, the largest Fourier peak over real frequencies is 0.1042314129 to ten decimal places. Reversal and global color exchange account for all four maximizers. This is below the sufficient threshold 6/(5π)≈0.382. A single value of k cannot decide whether sufficiently large k meet the criterion. [Certificate and proof](fourier/Six_term_spectrum.md)

## Verification

Extract the entire package and run the following command with ordinary Python 3 and assertions enabled.

    python3 replay.py

The replay checks the previous five-term certificate, the refined five-term data, both seven-term calculations, agreement of their cardinality and support, and the all-frequency six-term calculation. The scripts require only the Python standard library. The five-term implementation uses GMP for acceleration when available. Its README describes the pure-Python setting and shorter receipt check.

The separate Lean ZIP formalizes the cyclic-shift cardinality bound across all 156 rows of the predecessor five-term construction and the reflected-fiber mass inequality. It includes its own instructions and pinned toolchain. The numerical pool coefficients, the two new decimal bounds, and the Fourier criterion are outside that formalization. The clean rebuild output is in Lean_replay.log.
