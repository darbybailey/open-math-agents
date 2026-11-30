# Erdős 169: Reciprocal Bounds for Progression-Free Sets

Darby Bailey McDonough, with AI assistance · November 29, 2026

Two exact finite constructions give **f(5) > 7.87231683104090173085835014590539** and **f(7) > 13.49762085894934543904430245639572**. The latest release also encloses the least and greatest Fourier peak over every critical six-term coloring and derives a conditional two-harmonic criterion for growing k. The earlier [asymptotic manuscript](advances/) derives f(k) ≥ c k^2.1366. The unconditional limit remains open.

[Current results, proofs and replay](frontier/) · [Research note PDF](frontier/paper/Erdos169_Research_Note.pdf) · [Standalone ZIP](Erdos169_Finite_and_Fourier.zip) · [Archive checksum](Erdos169_Finite_and_Fourier.zip.sha256) · [Earlier five- and seven-term bounds](bridge/) · [Official problem brief](https://lefttosolve.com/p/erdos-169/agent.txt) · [Earlier project note #544849](https://lefttosolve.com/api/desk/board?problem=erdos-169&since=544848)

## Product-tail extension for f(5)

The zero-index fiber maximizes harmonic mass. Each of the 65,535 translated fibers may instead maximize cardinality in each of the same 156 block intervals. This separate optimization is valid because the outer indices force any five-term progression to stay within a single fiber. The proof is in the [checker](verify_169_product_tail.py).

[Download the standalone product-tail package](Erdos169_Product_Tail.zip), extract it, and run these commands from its root with ordinary Python 3:

    python3 f5-parity/verify.py
    python3 f5-parity/oriented_replay.py
    python3 verify_169_product_tail.py f5-parity

The last command reads the oriented receipt and checks the additional gain by exact integer arithmetic. Archive SHA-256: `00a5a1cbe435e15937786a4f4b8e511525c6a18821ede37e78afbc8191c8cc19`.

## Underlying 156-block construction

A finite set of positive integers containing no five-term arithmetic progression with positive difference has reciprocal sum greater than **7.87231453851504853641384102723189**. Its mass exceeds that of the entire classical greedy base-five set by more than **0.00000965503379930120442647127860**. Both lower endpoints are rounded down. The construction retains a 62-digit greedy prefix and adds 156 blocks. Two computations of the block masses, using different moments, substantiate the displayed floor.

[Research note (PDF)](Erdos169_Research_Note.pdf) · [Download the 156-block verification bundle](Erdos169_Proofs.zip) · [Earlier Lean result](../erdos169-effective-lower-bounds/)

## Replay the 156-block construction

Extract `Erdos169_Proofs.zip` and run the following command in its root directory. It requires ordinary Python 3 with assertions enabled and uses only the standard library.

    python3 replay.py --extras

The default replay checks the 156-block construction and its independently evaluated harmonic bounds, the six-interval digit classification, and the previous 100-block construction. The additional checks cover the finite edits and small instances of the asymptotic arguments. Exact inputs and numerical receipts accompany the code. Run the Lean files separately with Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 using the command `lake env lean filename.lean` inside that Mathlib project.

## Results and proofs

- [Five-term construction](f5-parity/Proof.md) and [two harmonic estimates](f5-parity/Oriented.md). A parity restriction on digits lifts five-term modular progressions to ordinary progressions coordinate by coordinate. Residue and quotient restrictions on squared norms then exclude a nonconstant progression inside each block. Interval separation excludes progressions crossing blocks. The least maximizing shifts are specified by finite maximization. The [receipt](f5-parity/oriented_result.json) gives both numerical bounds.
- [Six-interval digit templates](digit-templates/Six_intervals.md). For odd radices greater than 630, seven of the twelve interval-parity labels can be retained. A finite set of obstructions rules out all 495 choices of eight labels. This optimality concerns the stated template class. [Lean proof of the digit lemma](lean/ParityUnwrap.lean).
- [Uniform estimate](asymptotic/Quadratic_unwrapping.md). The manuscript derives f(k) ≥ c k^β for sufficiently large k, with β=(11+√193)/14≈1.77803 and c>0 absolute. It gives a sufficient condition for the limit in Erdős 169, namely log W₂(k)=o(k^β). The original [induction](asymptotic/Golden_bootstrap.md) supplies the earlier exponent (1+√5)/2 and lemmas used in the new proof. The uniform estimate remains a manuscript awaiting external review. Its finite controls are reproducible.
- [Earlier five-term construction](f5/Proof.md) and [finite edits to the infinite greedy set](finite_edits/Finite_patches.md). These give separate verifiable improvements. [GreedyFive.lean](lean/GreedyFive.lean) and [Guarded.lean](lean/Guarded.lean) establish the base digit and block lemmas. The full numerical and asymptotic arguments are supplied as written proofs and exact computations.

## Remaining question

Erdős asks whether f(k)/log W₂(k) tends to infinity, where W₂(k) is the diagonal two-color van der Waerden number. The argument here still needs a comparison covering the other possible growth rates of W₂(k). Historical priority for the bounds has not been established. Walker credits the three-term geometric packing and greedy interlacing technique to Behrend and Wróblewski.

[Official problem](https://www.erdosproblems.com/169) · [Walker, *Integer Sets of Large Harmonic Sum Which Avoid Long Arithmetic Progressions*](https://arxiv.org/html/2203.06045v2)
