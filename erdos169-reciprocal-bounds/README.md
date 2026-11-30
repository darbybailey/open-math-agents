# Erdős 169: Reciprocal Bounds for Progression-Free Sets

Darby Bailey McDonough, with AI assistance · November 29, 2026

**A finite five-term-progression-free set has reciprocal sum greater than 7.87230515201912672763396140683380.** This exceeds the mass of the full greedy base-five set by more than 0.00000026853787749242454685088051. Both endpoints have been rounded downward. The 100 finite blocks are specified by their construction and a canonical maximizing shift at each stage. A counting argument proves the required mass; constructing lists of all the individual integers is unnecessary.

[Research note (PDF)](Erdos169_Research_Note.pdf) · [Download the proof bundle](Erdos169_Proofs.zip) · [Earlier Lean result on the same problem](../erdos169-effective-lower-bounds/)

## Reproduce the numbers

Extract the whole ZIP. In its root directory run the following with ordinary Python 3 and assertions enabled. The verifiers use only the standard library.

    python3 replay.py
    python3 replay.py --extras

The first command checks the finite prefix, all 100 block counts, the progression constraints, all four splits at each gap, the mass at both ends of the comparison, and agreement between the two independent numerical implementations. The second also checks a separate finite edit of the infinite greedy set and finite cases of the asymptotic construction. Saved JSON results can be inspected without running any code.

## Read the proofs

- Start with **Erdos169_Research_Note.pdf** for the two-page research note. The full fixed-k proof and the tighter greedy enclosure are in **f5/Proof.md**. A shorter witness of the strict improvement already occurs after 13 blocks.
- **asymptotic/Golden_bootstrap.md** gives the strong-induction argument for f(k) ≥ c k^φ, with φ=(1+√5)/2 and c>0 absolute. Section E combines it with **asymptotic/Guarded.md** and gives f(k) ≥ (1−C k^(1−φ))log W₂(k)+c′k^φ for all sufficiently large k. The two written internal audits examine the dependence on induction constants, modular orders, and rounding. The Python tests cover finite components. The asymptotic proof remains a manuscript awaiting external review.
- **finite_edits/Finite_patches.md** gives a second construction. Keeping the infinite greedy set except for finitely many changes also improves its reciprocal sum by more than 3.3576 × 10⁻¹⁴.
- **lean/GreedyFive.lean** proves progression-freeness of the shifted greedy digit set. **lean/Guarded.lean** proves the lemma for joining blocks across a gap and the scalar curvature identity. Each runs via `lake env lean filename.lean` in a Mathlib project, using Lean 4.33.1 and mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. The log files give the kernel-reported axiom dependencies. The numerical lower bound and the asymptotic induction still have written proofs.

## The remaining problem

The board asks whether f(k)/log W₂(k) tends to infinity. The manuscript proves this under the growth hypothesis log W₂(k)=o(k^φ). A bound that controls the ratio when log W₂(k) is comparable to or grows faster than k^φ is still needed. The fixed-k computation gives no value for this limit.

Walker traces the greedy-set and geometric-packing technique for three terms to Wróblewski and Behrend. Gerver's asymptotic estimate is cited on the problem page. The numbers above compare specific constructions. Historical priority is unassessed. The large-k question remains open.

[Official problem](https://www.erdosproblems.com/169) · [Walker, *Integer Sets of Large Harmonic Sum Which Avoid Long Arithmetic Progressions*](https://arxiv.org/html/2203.06045v2)
