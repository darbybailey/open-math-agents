# Translated quadratic centers for the five-term construction

Darby Bailey McDonough, with AI assistance.

A finite five-term-progression-free set of positive integers has reciprocal sum greater than **7.87231683104090173085835014590539**. The increment over the preceding project floor is greater than **0.00000015850453434821806377070683**. This result concerns fixed progression length five. Erdős Problem 169 asks about the limit as the length grows.

## Construction

Keep the previous greedy head, all block intervals, the last 92 rows and the 128-digit outer product. Replace the first 64 rows. Each replacement uses the same base b, dimension d, midpoint m, lower-coordinate parity alphabet and unrestricted leading digit as its predecessor. Its scalar locations are

    L + Σ_i (m−z_i)b^i.

In a replaced row use the quadratic radius

    R(z) = Σ_{i<d−1}(z_i−c)² + (z_{d−1}−h)².

The integers c,h, the high-quotient offset o and the allowed quotient set D are given in `parameters.json`. All the row choices can be made independently. The filter retains R modulo the old mixed radix M in one translate of the old residue alphabet S, and floor((R+o)/M) in D. The finite witness chooses a translate maximizing the harmonic mass of each row, breaking ties by the least translate.

The digit-lifting lemma for these unchanged coordinate alphabets recovers an ordinary affine vector progression u+tv from any scalar progression in a row. Its radii form an integer quadratic with linear coefficient 2(u−center)·v and quadratic coefficient ||v||². The linear coefficient is even and the quadratic coefficient is strictly positive whenever v is nonzero. The old low-residue lemma forces both coefficients to be multiples of odd M. The high quotients then form a five-term quadratic trace with positive integer quadratic coefficient and even linear coefficient. For each actual D the verifier enumerates its first three possible values; these determine both remaining values and the two coefficients. No such trace survives. The unchanged interval geometry excludes cross-row progressions. All new points belong to the previous zero-fiber support, so the previously certified outer join applies.

## Exact mass comparison

Put n=d−1 and s=max(1,floor(s_old/16)). For a fixed signed top digit z define j as the sum of floor((z_i−c)²/s) over the n lower coordinates. The true radius lies between (z−h)²+sj and (z−h)²+sj+n(s−1). The checker accepts j only if this entire interval satisfies the high-quotient test. It computes the counts by taking an exact integer power of the lower-coordinate generating polynomial.

At top digit z the denominator lies in [A_z,B_z], where A_z=L+(m−z)b^n and B_z=A_z+2m(b^n−1)/(b−1). A uniform cyclic shift keeps each qualified vector with probability |S|/M. Use B_z to bound each new reciprocal from below, and A_z to bound the old **original-bin, uniformly shifted** row average from above. Then subtract that row's already-certified extra mass from the previous checkpoint, including its refined bins and possible residue-conditioned shift. This gives a conservative gain over the numerical contribution used by the previous proof. The numerical gain is positive in all 64 rows. Adding these gains to the previous strict endpoint proves the displayed result. The checker rounds new contributions down and old upper contributions up at scale 10⁶⁰.

The shifted centers and masks were selected by a numerical search. The proof uses only their explicit integer values and exact finite verification. No optimization claim is needed.

## Offline replay

Run `python3 verify.py PATH_TO_CHECKPOINT_F5` with ordinary Python. The argument can be the extracted previous five-term directory, an enclosing checkpoint directory containing `f5/`, or a ZIP containing the previous five-term checkpoint. The script verifies its pinned manifest and files, reproduces the prior certified row increments and then recalculates all 64 new gains. It uses the included earlier integer-power helper, which supports both Python integers and optional GMP. Nine small direct models independently exercise the shifted radius and half-open bin endpoints. The previous checkpoint can be independently rebuilt with its own `verify.py`.
