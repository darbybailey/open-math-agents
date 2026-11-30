# What combining critical color palettes can prove about Erdős 169

Let a building block have logarithmic length \(L_i=\log b_i>0\) and certified density \(0<\rho_i<1\). A finite product of blocks contributes the sum of their logarithmic lengths and the product of their densities. Intersections or unions of different products are outside this definition. In the application the alphabets have no nonconstant modular \(k\)-term progression. The usual mixed-radix digit proof and circular translation give an ordinary progression-free subset of every interval up to the product length with at least its product density. The accompanying [mixed-radix proof](https://github.com/darbybailey/open-math-agents/tree/erdos169-effective-lower-bounds/erdos169-effective-lower-bounds) and the project's [guarded comparison](https://github.com/darbybailey/open-math-agents/blob/40a74e7ca71416420df2fdb92e235d7cad51aa41/erdos169-reciprocal-bounds/asymptotic/Guarded.md) convert an integrated density lower estimate into a lower bound for \(f(k)\), with a factor tending to one and a bounded floor loss.

For \(x>0\), let \(h(x)=\sup_{L_i\ge x}\rho_i\), and let \(h_\times(x)\) be its analogue when every finite word of building blocks is available, with repetitions. An empty supremum is zero. Each function is nonincreasing.

## A sharp bound on the gain from optimizing all products

For any finite or countable catalogue,
\[
 \int_0^\infty h(x)\,dx\ \le\ \int_0^\infty h_\times(x)\,dx
 \ \le\ \int_0^\infty\frac{h(x)}{1-h(x)}\,dx . \tag{1}
\]
The right integrand is understood as infinity when \(h(x)=1\). In particular, if all supplied densities are at most one half, optimizing every mixed product improves the integrated profile by at most a factor of two. This constant is sharp even for a single block: a block of length \(L\) and density \(1/2\) contributes \(L/2\) alone and \(L\) under all its powers.

For the proof, write \(c_i=-\log\rho_i\) and \(c(u)=\inf_{L_i\ge u}c_i=-\log h(u)\). For an arbitrary word of cost at most \(y\), the number of its letters with \(L_i\ge u\) is at most \(\lfloor y/c(u)\rfloor\). Integrating that count in \(u\) gives the total length. In particular, with \(M(y)\) the supremum of the lengths of words of cost at most \(y\),
\[
 M(y)\le \int_0^\infty \lfloor y/c(u)\rfloor\,du .
\]
First use finite catalogues, where every positive cost is bounded below and all suprema at finite budget are attained. The layer-cake identity reads \(\int h_\times=\int_0^\infty e^{-y}M(y)dy\). Integrating the upper bound in \(y\) and writing the floor as a sum of successive indicators gives \(\sum_{j\ge1}\exp(-jc(u))=h(u)/(1-h(u))\). This proves (1) for finite catalogues. Exhaust an infinite catalogue by finite ones and use monotone convergence on both sides.

There is an explicit extension to arbitrarily dense alphabets. Let \(\mathcal H\) consist of blocks of density greater than one half, put
\[
 A=\sup_{i\in\mathcal H} L_i\rho_i/(1-\rho_i),\qquad B=\int h_{\mathrm{low}},
\]
where the second envelope uses only the remaining blocks. Then
\[
 \max(A,B)\le\int h_\times\le A/\log 2+2B. \tag{2}
\]
The single block powers give the first bound. The length from dense letters of any word of cost at most \(y\) is at most \(y\sup_{\mathcal H}L_i/(-\log\rho_i)\le yA/\log2\), because \((e^c-1)/c\le1/\log2\) on \(0<c\le\log2\). The other letters have length at most the low-density catalogue's \(M(y)\). Integrating gives (2). Consequently a divergent gain, normalized by \(\log W_2(k)\), from arbitrary mixed products can occur only if already accounted for by the individual dense blocks' best repeated gain or by the single-step sparse envelope (allowing the dominant source to vary with \(k\)).

## Application to all numbers of colors

Let \(W_r(k)\) be the least interval length forcing a monochromatic \(k\)-progression in every \(r\)-coloring. Consider the ideal catalogue \(L_r=\log(W_r(k)-1)\), \(\rho_r=1/r\), \(r\ge2\). Here the inputs are the guaranteed pigeonhole densities. Any greater measured color-class density is a richer input. With \(L_1=0\) as a bookkeeping convention, (1) specializes to
\[
 \sum_{r\ge2}(L_r-L_{r-1})/r\ \le\ \int h_\times\ \le\
 \sum_{r\ge2}(L_r-L_{r-1})/(r-1)\ \le\ 2\sum_{r\ge2}(L_r-L_{r-1})/r .
\]
For a finite last color \(R\), the left expression is \(L_R/R+\sum_{r=2}^{R-1}L_r/[r(r+1)]\). Thus arbitrary repetition and scale-by-scale optimization over **all** color counts cannot turn a bounded normalized single-palette integral into a divergent one. Arithmetic rectification of the ordinary color classes has to be performed separately. This bound describes the ideal numerical guarantees obtainable from the supplied lengths and densities. It does not bound \(f(k)\) or the best density from an individual optimized translation.

## Exact two- and three-color improvement in a range

Give binary blocks length 1 and density \(1/2\), and ternary blocks length \(1+\epsilon\) and density \(1/3\), where \(0\le\epsilon\le1/2\). Then the exact mixed-product integral is
\[
                      \int h_\times=1+\epsilon/6.
\]
Every pair of ternary factors is dominated by three binary factors, of length 3 and density \(1/8\) versus at most 3 and density \(1/9\). An optimal word therefore uses at most one ternary factor. On each interval \((j+1,j+1+\epsilon]\), \(j\ge0\), that one factor improves the baseline by \(2^{-j}(1/3-1/4)=2^{-j}/12\). Elsewhere the all-binary product is optimal (up to ties). The all-binary integral is 1, and the improvement integrates to \(\epsilon/6\).

Consequently if \(\liminf_{k\to\infty}\log W_3(k)/\log W_2(k)\ge1+\epsilon\), then \(\liminf f(k)/\log W_2(k)\ge1+\epsilon/6\) for \(0\le\epsilon\le1/2\). To apply the transfer, for any fixed \(0<\epsilon'<\epsilon\) take initial intervals of lengths \(W_2(k)-1\) and \(\lfloor (W_2(k)-1)^{1+\epsilon'}\rfloor<W_3(k)\), select largest color classes and rectify each to a cyclic alphabet of respective density \(1/2-o(1)\) and \(1/3-o(1)\) in radices at least the source lengths. The project's linear digit unwrapping argument gives the needed asymptotically negligible loss by using a nearby outer radix coprime to all small denominators and intersecting a largest color class with its unwrapping digits. For any fixed number of bands, costs tend to the ideal costs. Sum a finite initial set of bands, apply the guarded comparison, then let the number of bands tend to infinity and \(\epsilon'\uparrow\epsilon\). The premise on the actual three-color numbers remains open. This improves the project's previous coefficient \(1/12\) in the indicated conditional comparison. The theorem does not show any strict unconditional improvement of the unit limit inferior.

For a finite catalogue with integer color counts and integer-scaled logarithmic lengths, the independent exact check compares generation of all words in a finite range to a dynamic programme on exact length, verifies the universal bound, and tests the binary–ternary formula. Run `python3 check_palette.py`.
