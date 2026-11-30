# Five-term progressions and residue-dependent radius filters

A finite set of positive integers avoiding nonconstant five-term arithmetic progressions has reciprocal sum greater than **7.87231684404014744721508264457042**. Replacing 49 rows raises the preceding certified lower bound by more than **0.00000001299924571635673249866503**. [Predecessor and digit-lifting proof](https://github.com/darbybailey/open-math-agents/tree/b701e22f85d8362adca71606580d5aa6c58b7b06/erdos169-reciprocal-bounds/frontier/five)

## Why the filter can vary

Use the predecessor's digit box, scalar encoding, odd modulus $M$, and low-radius alphabet $S$ modulo $M$. With $n=d-1$ lower coordinates, define the radius
$$
R=\sum_{i=0}^{n-1}(z_i-c)^2+(z_n-h)^2.
$$
For every residue $r$ choose a finite set $D_r$ which contains no entire trace $a+bt+et^2$ for $t=0,1,2,3,4$, with even integer $b$ and positive integer $e$. Admit a vector when its radius residue belongs to a common translate of $S$ and its quotient $\lfloor R/M\rfloor$ belongs to $D_{R\bmod M}$. Each mask in the witness covers a specified half-open interval of residues.

The digit-lifting lemma recovers an affine vector sequence $u+tv$ from a scalar progression in the row. Its radius has the form $A+Bt+Ct^2$, with $B$ even and $C=\|v\|^2$. The low filter forces a common residue and makes $B,C$ divisible by $M$. The five quotients therefore form a quadratic trace with even linear coefficient $B/M$ and positive quadratic coefficient $C/M$ for nonzero $v$. All five face the same mask $D_r$, which excludes the trace. The predecessor's interval and product arguments exclude progressions between rows and between fibers.

## Counting and the replacement calculation

For fixed top digit $z$, group lower vectors by the sum $j$ of their individual floored squared distances divided by the predecessor's bin width $s=\max(1,\lfloor s_{\mathrm{old}}/16\rfloor)$. Each radius lies between $(z-h)^2+sj$ and $(z-h)^2+sj+n(s-1)$ inclusive. Count a bin only when that entire interval satisfies the quotient test. The coefficient of degree $j$ in the $n$th power of the lower-coordinate histogram gives the exact multiplicity.

Let $C_z$ be the resulting count. In radix $b$ the largest scalar denominator at that top digit is $U_z=L+(m-z)b^n+2m(b^n-1)/(b-1)$. Averaging over the low-alphabet translate keeps each eligible vector with probability $|S|/M$. A lower bound on the row contribution is consequently
$$
10^{-60}\sum_z\left\lfloor\frac{10^{60}|S|C_z}{M U_z}\right\rfloor .
$$
Choose the least shift maximizing actual harmonic mass to specify the row.

The preceding proof used the same lower-bound formula, with that row's earlier mask and centers, and subtracted fixed earlier contributions. Each replaced row had a strictly positive predecessor increment. Thus its old formula occurs additively in the certified total. Substitution of the new formula increases that total by the difference of the two directed estimates. The head, other rows and positive-index fibers retain their earlier choices. Summing all increments gives exactly **12999245716356732498665032092418552165204675133103625** in units of $10^{-60}$. Downward truncation gives the displayed endpoint.

## Replay

Both scripts take the path to the pinned `frontier` directory. The second independently scans accepted radius intervals, checks masks by direct quadratic evaluation, and reconstructs all 49 increments. The scripts share the pinned integer-power helper and predecessor data. Ordinary Python 3 with assertions enabled suffices.

```sh
python3 verify.py ../../frontier
python3 audit.py ../../frontier
```
