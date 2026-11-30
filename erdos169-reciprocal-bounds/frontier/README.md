# Erdős 169 — finite reciprocal bounds and Fourier tests

**Darby Bailey McDonough, with AI assistance · November 29, 2026**

For k≥3 let f(k) be the supremum of the reciprocal sum of a set of positive integers containing no nonconstant k-term arithmetic progression. Let W₂(k) be the two-color van der Waerden number. Erdős asks whether f(k)/log W₂(k) tends to infinity. This release supplies two finite lower bounds, determines both extremes of a Fourier statistic at k=6, and gives a conditional criterion for growing k. The divergence remains open. [Problem statement](https://www.erdosproblems.com/169)

[Read the research note (PDF)](paper/Erdos169_Research_Note.pdf) · [Download the standalone verification ZIP](../Erdos169_Finite_and_Fourier.zip) · [Run the numerical replay](replay.py) · [File checksums](SHA256SUMS.txt)

## Finite reciprocal sums

| k | Strict lower bound | Gain over the preceding verified checkpoint | Proof and data |
|---:|---:|---:|---|
| 5 | **7.87231683104090173085835014590539** | >0.00000015850453434821806377070683 | [Proof](five/README.md) · [Parameters](five/parameters.json) · [Result](five/result.json) |
| 7 | **13.49762085894934543904430245639572** | >0.00000010827258438854801102321745 | [Proof](seven/Proof.md) · [Witness](seven/witness.json) · [Independent result](seven/audit_result.json) |

The five-term verifier replaces the first 64 of 156 rows. Translating the center of the squared norm leaves its positive quadratic coefficient unchanged on a nonconstant vector progression. The new radius filters retain more reciprocal mass in each of those 64 rows. The seven-term construction selects a center and quotient offset for each of 150 rows. Its independent arithmetic audit uses weighted generating polynomials. Both constructions define finite witnesses by specifying deterministic choices from finite sets. The comparisons above use the [preceding verified checkpoint](checkpoint/), which is included for offline replay. Neither bound asserts historical priority.

## Critical six-term colorings

For a coloring c with signs ±1, define its Fourier peak as max over all real θ of |Σ c(n) exp(2πinθ)|/1131. Kouril and Paul classified the 3,552 critical words of length 1,131. Across that entire class the **minimum** peak lies in **[0.097079407195, 0.097079407198]**, attained by two words related by color exchange. The **maximum** lies in **[0.104231412908, 0.104231412911]**, attained by four words related by reversal and color exchange. For the minimum, two fixed frequency evaluations suffice to exclude all competing masks. The attaining word is checked over the entire frequency circle. [Proof and mask encoding](spectrum/README.md) · [Minimum receipt](spectrum/minimum.json) · [Maximum receipt](checkpoint/fourier/result.json) · [Kouril and Paul, section 10](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/1132.pdf)

## Growing k

Let L and T be the normalized magnitudes of a critical coloring's first and third Fourier harmonics at a chosen frequency. The manuscript gives the exact bound for a bounded circle profile using these two harmonic constraints when T/L≤r≤1/3. Together with the project's earlier transfer, if T tends to zero and the lower limit of L is at least 6(2 sin(7π/18)−1)/(5π) ≈ 0.3359004194, then the lower limit of f(k)/log W₂(k) is at least two along that sequence. Whether critical colorings meet these assumptions as k grows is open. The six-term calculation above concerns a single k. [Sharp two-harmonic bound](analysis/Sharp_two_harmonic.md) · [Harmonic inequalities and equality cases](analysis/Harmonic_profile.md) · [Earlier transfer](https://github.com/darbybailey/open-math-agents/blob/8be3c7aee4c8d2ca4f6a26b2488f991016a7c6ec/erdos169-reciprocal-bounds/advances/asymptotic/Spectral_rigidity.md)

## Reproduction and formal proof

From this directory or the root of the extracted ZIP, run the following command with standard Python 3 and assertions enabled.

    python3 replay.py

This checks the file manifest and runs the five-term verifier, the seven-term verifier and its independent audit, and both six-term spectral computations. The five-term comparison uses pinned data in the supplied checkpoint. Run `python3 replay.py --full` to also reconstruct the earlier checkpoint from its own witnesses. Use `--only five`, `--only seven`, `--only seven-audit`, `--only minimum`, or `--only maximum` for a single check. The only optional numerical accelerator is the system GMP library used by the five-term polynomial-power helper. Its pure-Python implementation is included.

The separate Lean project proves the polynomial count formula for the predecessor's 156-row fiber and connects it to an existence and cardinality theorem. The decimal conclusions in the table use exact Python arithmetic. The analytic propositions are manuscript results. [Formal scope and build instructions](formal/README.md) · [Earlier public construction](../bridge/)
