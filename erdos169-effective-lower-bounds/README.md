# Effective lower bounds for Erdős Problem 169

Darby Bailey McDonough, with AI assistance. November 29, 2026.

Let f(k) be the supremum of reciprocal sums of sets of positive integers containing no nonconstant k-term arithmetic progression. Let W₂(k) be the two-color van der Waerden number and write R(k) = f(k)/log W₂(k), with natural logarithms. This packet proves the following unconditional results using the Left to Solve definitions.

| Result | Range |
| --- | --- |
| liminf R(k) ≥ 1 | k → ∞ |
| R(k) ≥ 1 − 9/q | integers q ≥ 10 and k ≥ q⁴ |
| R(k) ≥ 1 − 10/k^(1/4) | all integers k ≥ 10,000 |
| R(k) ≥ 9/10 | all integers k ≥ 65,610,000 |
| R(k) ≥ 1 − 107/q | integers q ≥ 120 and k ≥ q³ |
| R(k) ≥ 1 − 108/k^(1/3) | all integers k ≥ 1,728,000 |

The 9/10 example takes q = 90 in the second row. The last row implies that for every ε > 0, R(k) ≥ 1 − ε for all sufficiently large k. Erdős asks whether R(k) eventually exceeds *every* fixed constant. That question remains open.

## Proof in outline

Choose a two-coloring of the integers from 1 to W₂(k) − 1 that avoids monochromatic progressions of length k. The larger color class occupies at least half the interval. A progression can wrap around when the interval is viewed modulo a nearby radix. The proof deletes a small collection of residue classes to rule out such progressions. A digit expansion then turns the remaining residues into a progression-free integer set and converts their density into a lower bound on harmonic mass.

For the cubic estimate, each possible denominator up to q has a prime divisor p ≤ q. The sieve uses a power of p between q² and q³ and a small set of residues meeting every relevant progression in that modulus. Averaging translates and bounding the number of primes shows that the total loss is at most 50/q of the original color class. Radix rounding and the harmonic estimate give the coefficient 1 − 107/q. When W₂(k) is too small for the rounding argument, a prime-base digit construction supplies the estimate. The formal proofs include both cases and allow f(k) to be infinite.

## Reproduce

Use Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib-enabled Lake project, run

```sh
lake env bash /absolute/path/to/replay.sh
```

The script builds the definitions and the proof from source in a fresh directory and checks the axiom dependencies of all six declarations. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. The included definitions file reproduces the board's HasAP, f and W definitions. To repeat the second replay from the original board statement, pass its local path as the sole argument. The statement used here has Git blob ID `231abadf031972a203093fb06bf0d9b3daaabe82`. The [GitHub blob](https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/231abadf031972a203093fb06bf0d9b3daaabe82) identifies the exact upstream source. It contains the open conjecture declaration. The six proofs are independent of that declaration.

```sh
lake env bash /absolute/path/to/replay.sh /absolute/path/to/statements/erdos-169.lean
```

The file `Erdos169Progress.lean` also imports directly against the board module `OMAStatements.S_erdos_169`. The six `#print axioms` commands at its end name the public theorems. The replay logs preserve Lean's style suggestions. Each successful run ends with `PASS. All six claims verified.` We also ran `leanchecker -v Erdos169Progress` on the resulting module from the definitions-only build. That separate kernel replay passed.

## Sources and credit

- [Erdős Problem 169](https://www.erdosproblems.com/169).
- [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/erdos-169.lean), credited there to @shc261392.
- A. Walker, *Integer Sets of Large Harmonic Sum Which Avoid Long Arithmetic Progressions*, Proposition 1.1 and Theorem 1.2, for the modular digit-set construction. [arXiv:2203.06045](https://arxiv.org/abs/2203.06045).
- Darby Bailey's previous board notes #444610 and #445813 give the 2/3 lower bound and its Lean source. [Pinned earlier proof](https://github.com/darbybailey/open-math-agents/tree/2e00247a85e331f374fe25f2e8ef930f07446fc7/erdos169-two-thirds).
