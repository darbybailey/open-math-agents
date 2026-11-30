# Erdős 169 — finite bounds, odd Fourier harmonics, and the growth of f(k)

Darby Bailey McDonough, with AI assistance.

Let $f(k)$ be the supremum of the reciprocal sums of sets of positive integers avoiding nonconstant $k$-term arithmetic progressions. The two-color van der Waerden number is $W_2(k)$. Erdős asks whether $f(k)/\log W_2(k)$ tends to infinity. The unrestricted comparison remains open. [Problem statement](https://www.erdosproblems.com/169)

[Research supplement (PDF)](paper/Erdos169_Supplement.pdf) · [Standalone verification ZIP](../Erdos169_Fourier_and_Digit_Estimates.zip) · [Previous research note and certificates](../frontier/)

## Exact finite results

| Length | Strict lower bound on $f(k)$ | Increase over preceding published floor | Construction |
|---:|---:|---:|---|
| 5 | **7.87231684404014744721508264457042** | >0.00000001299924571635673249866503 | [Proof and audit](five/README.md) |
| 7 | **13.49762145055698594722091100573884** | >0.00000059160764050817660854934312 | [Proof and witness](seven/Proof.md) |

For five terms, a progression that survives the low-radius filter must have a common residue. Choosing a separate quotient mask within each band of residues improves 49 rows. Two implementations agree on every scaled increment. For seven terms, the verifier compares 150 candidate filters and 54 alternative digit boxes, all contained in the previously certified intervals. It improves the harmonic estimate on every row. A second calculation rebuilds the seven-term head, selected rows and outer tail and gives a slightly higher floor. The table reports the bound verified by both methods. The finite claims above are exact-arithmetic certificate results. The proof files explain the reductions from progression avoidance to the checked conditions.

## Two growing-length results

**Power-law growth.** Assuming Theorem 1.3 of Hu's inverse Weyl preprint and the project's earlier digit and transfer lemmas, the manuscript obtains $f(k)\gg_\gamma k^\gamma$ for every fixed $\gamma<2+1/8+\sum_{j\ge3}1/(2^j(2^j-1))$. This includes **2.14836**, improving the project's earlier exponent of 2.1366. Rational checks verify the exponent arithmetic. If $\log W_2(k)=o(k^\gamma)$ for one such exponent, the desired divergence follows. The growth of $W_2(k)$ in the unrestricted problem is the missing estimate in this deduction. [Proof and dependencies](growth/Higher_degree_transfer.md) · [Hu, Theorem 1.3](https://arxiv.org/abs/2609.02478v1)

**Fourier criterion.** Let $C_j$ denote the normalized $j$th harmonic of a critical coloring at a chosen frequency. If $C_3,C_5$ tend to zero and $\liminf |C_1|\ge0.320469524783$, the project's transfer gives $\liminf f(k)/\log W_2(k)\ge2$ on that sequence. The previous threshold with only $C_3$ tending to zero was approximately 0.3359004194. If every fixed higher odd harmonic tends to zero, the sufficient threshold is 0.3. The sharp constants for bounded circle profiles come from classical coefficient interpolation. The manuscript also determines their rate of convergence. Finding critical colorings with these properties remains open. [Derivation and assumptions](fourier/Fourier_hierarchy.md) · [Directed numerical enclosures](fourier/hierarchy.json)

## Reproduction

From this folder in the repository or the extracted ZIP, run

```sh
python3 replay.py
```

The script checks its manifest, both five-term calculations, the seven-term witness and its independent audit, the rational Fourier enclosures, the independent two-switch calculation, and the rational exponent inequalities. Add `--full` to rebuild the pinned predecessor and its earlier checkpoint as well. Use ordinary Python 3 with assertions enabled. The included integer-power helper uses GMP if available and otherwise uses Python integers. The analytic manuscripts are proofs on paper subject to their stated inputs. The exact scripts certify their numerical constants. The predecessor's Lean proofs and their scope are documented in the [prior release](../frontier/).
