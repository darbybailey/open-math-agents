# The least and greatest Fourier peaks at length 1,131

Let L(c) be the maximum, over every real frequency θ, of |Σ c(n) exp(2πinθ)|/1131. The Kouril–Paul classification gives 3,552 critical two-colorings at k=6. The rigorous extremal ranges over that entire class are

| Statistic | Lower endpoint | Upper endpoint | Number of attaining words |
|---|---:|---:|---:|
| Minimum of L(c) | 0.097079407195 | 0.097079407198 | 2 |
| Maximum of L(c) | 0.104231412908 | 0.104231412911 | 4 |

[Published coloring classification, §10](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/1132.pdf) · [Maximum proof and independent replay](../checkpoint/fourier/Six_term_spectrum.md)

## Why just two frequencies eliminate all rivals for the minimum

Use the 11-bit encoding of the Kouril–Paul glue signs in the maximum proof. Fixing the sign of the first block leaves 1,776 admissible masks. The candidate is 1453. After the half-frequency modulation described in that proof, evaluate each of its 1,775 rivals at 222756/524288 and 227292/524288. For every rival at least one evaluation gives a normalized magnitude greater than 0.097088799827. Since a word's peak is at least its value at either frequency, the two exact evaluations are enough to exclude all rivals once an all-frequency upper bound for the candidate has been proved. This step does not rely on the rivals attaining their maxima at those frequencies.

For mask 1453 the checker uses the entire half-period coarse grid. The other half has the same magnitudes by conjugation. The two real character factors and the eleven glue terms have the directed rounding bounds derived in the maximum proof. At a continuous maximum of the centered polynomial, the aligned real component has derivative zero. Taylor's theorem bounds the loss to the nearest grid point in unnormalized units by π²Σ(n−565)²/(2D²). Using D=524288 leaves only the three coarse centers 227294, 227295, and 227296. Exact directed evaluation on a 1024-times finer grid in those cells, followed by the same Taylor bound, gives the displayed interval for mask 1453. Its upper endpoint falls below the independently certified lower bound for every competitor.

The mask is palindromic and reversing the word preserves its fixed blocks. Its global color exchange is the only other minimizer. The earlier maximum is attained by masks 683 and 1706 and their global color exchanges. The checker verifies every six-term progression directly for each extremizing template used in the fine calculation.

Run `python3 minimum.py` for the new minimum and `python3 ../checkpoint/fourier/check_six.py` for the maximum. The calculations apply to this single value of k. They give no uniform Fourier lower bound for increasing k.
