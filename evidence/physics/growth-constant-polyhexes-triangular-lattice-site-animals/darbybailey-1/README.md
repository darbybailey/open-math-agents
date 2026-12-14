# Fixed polyhexes via outside-in wall restoration

Darby Bailey (@darbybailey), with OpenAI Codex

For the [growth constant of fixed polyhexes](https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals) the proposed interval is

$$4.8049 \le \lambda_H \le 5.4078511.$$

The lower endpoint comes from [Vöge and Guttmann (2003)](https://doi.org/10.1016/S0304-3975(03)00229-9), as permitted by the one-sided contract. The upper endpoint improves the proposal 5.4078609 in [#270489](https://github.com/lefttosolve2/open-math-agents/pull/270489). The exact value remains open.

Two changes sharpen the upper estimate. Restore a forbidden wall from its farthest sites inward. Paths can now use sites closer to a mark that will be forbidden only later. In addition, keep the probability mass and a bound on the first moment of witness length. This lets a one-site event cost less of the pivot exponent than a six-site event.

## Finite recursion

Take the triangular graph with steps $\pm(1,0),\pm(0,1),\pm(1,-1)$ on a torus of period $L>100$ in both coordinates. Let $C_{S,F}(t)$ sum $t^{|A|}$ over subsets containing all marks $S$, avoiding the wall $F$, with at least one mark in every component. These are finite polynomials. With no marks the only choice is empty, of weight one. A forbidden mark gives weight zero.

In each table row choose a pivot $p\in S$. Write $U=N(p)\setminus(S\cup F)$ for its undecided neighbours. For every $M\subseteq U$ of occupied neighbours charge $t$ for the pivot and remove it. Use new marks $T=(S\setminus\{p\})\cup M$ and wall $J=F\cup\{p\}\cup(U\setminus M)$. Every resulting component contains a new mark, since any piece separated by removing the pivot contains an occupied neighbour. A branch uses this child directly or partitions $T$ into two nonempty groups $G,H$.

For a split give every nonmark neighbouring any mark to the first of $G,H$ it neighbours. Colour marks and all occupied sites of known ownership by their group, with $G$ left. Flood from the left through uncoloured occupied sites. All remaining occupied sites go right. Each left component reaches a mark of $G$. Each remaining uncoloured region met a precoloured site on some path to a mark. It must have met a right site since the left flood never reached it. Thus each right component reaches $H$. Each child's wall includes $J$, the other group's marks and its owned sites. Call the respective walls $D,E$.

The pair determines the original by union and reinsertion. The child weights multiply. Every right site that is neither a mark nor owned must be outside the closed neighbourhood of the entire left piece. This *flood exclusion* will discount some incompatible pairs.

Denote table capacities by $Y_i>0$. For the moment suppose $C_i(t)\le Y_i$ for every row at some $0<t\le x=1/b$, with $b$ determined below. We allow alignment by translations and lattice symmetries sending the marks exactly to the requested marks and the tabulated wall into the requested wall. The omitted wall sites give the following corrections.

## Outside-in restoration

Under the probability proportional to the weights of a class, an untested allowed site adjacent to a known occupied one has conditional occupation probability at least $t/(1+t)$. Inserting the site into any configuration lacking it is injective, preserves all previous observations and multiplies weight by $t$. Hence the region reached from the marks by independent site percolation with parameter $t/(1+t)$ lies inside the occupied set in a coupling. At each step explore a neighbour of the already reached sites, comparing one fresh uniform number both to the percolation probability and to the conditional probability in the class. Finish unsampled sites conditionally. This uses only paths from marks and requires no global stochastic monotonicity.

Write $F_0\subseteq F_1$ for the aligned and requested walls. The ratio after restoring one missing site to the previous weight is one minus its occupation probability just before restoration. Use breadth-first distance from the marks avoiding only $F_0$. Restore missing sites in **decreasing distance**, breaking ties arbitrarily. Ignore the discounts at distance greater than six and at unreachable sites. When restoring a site at distance $d$, every site in a strictly earlier layer remains available, including those belonging to $F_1\setminus F_0$. A detour within layer $d$ uses only sites outside $F_1$. This explains why the breadth-first scan in the code blocks just the smaller wall, while its lateral test blocks the entire larger wall. Each resulting bound is valid in the specified restoration order. We may multiply upper bounds on the ratios in any order.

At auxiliary probability $p_0=125/801$ put $q=1-p_0$. The following are lower bounds on reaching the target. The event used for thinning is existence of an open path of at most the stated length, even when an individual sufficient test inspects closed sites.

* For $d=1$ take $p_0$ and length one.
* For $d=2$ take $p_0(1-q^k)$ with $k$ neighbours in layer one.
* For $3\le d\le6$, order the $k$ neighbours in layer $d-1$ by their counts $h_i$ of neighbours in layer $d-2$, largest first and indexed from zero. Require the target open. Use the first open predecessor, its first open predecessor, and a fixed shortest path down to a mark. The untested lower layers give a bound $p_0^{d-1}\sum_{i=0}^{k-1}q^i(1-q^{h_i})$.
* For $2\le d<6$ add the disjoint case in which all $k$ predecessors are closed. Let $s$ be the number of adjacent sites in layer $d$ outside $F_1$ having a predecessor outside the tested $k$. Use the first open such site, a fixed untested predecessor and its fixed path to a mark. This adds $q^k(1-q^s)p_0^d$.

The checker caches the first two breadth-first layers whenever the omitted wall misses the entire radius-two ball. Those layers are determined by the marks and the intersection of the aligned wall with that ball. No path of at most two steps can visit any site outside it. In this case there are no charges in the first two layers, and the scan resumes at distance three with precisely the same first and second layers. In other cases it starts from the marks.

For $d\ge2$ a success is witnessed by at most $\min(d+1,6)$ open trials. All tests round their probability lower bound down to the grid $1/R$ where $R=10^7$.

For the ordinary split estimate we also use an event on the product of the restored children. Consider paths from a left-owned site to a right-owned site through one to four unowned nonmark interior sites allowed on both sides. Cut each path into a left prefix and right suffix with the last interior site in the suffix. Opening the two subpaths on their respective sides reaches them from their adjacent marks. The first site of the suffix violates flood exclusion. The program selects up to 16 such events. A bit identifies a site and side. Conditional enumeration for their union branches on a bit, dropping clauses that use it when closed or removing that requirement when open. This gives the union probability exactly at $p_0$ before rounding down. Every individual success requires at most six open trials.

## A length-dependent bound uniform in the fugacity

Put $r=t/x$. The verifier checks $(1+b)p_0\le1$, so $t/(1+t)\ge r p_0$. The product of the bounds on all survival ratios can be represented by independent auxiliary experiments, one for each restoration and, where applicable, the pair test. This independence concerns the bounds alone. Each underlying conditional ratio has already been bounded separately.

At $p_0$, experiment $i$ has probability at least $a_i/R$ of success with an open witness of size at most $d_i$. Keep disjoint success masses as follows. Start with integer survivor mass $z=R$ and moment $m=0$. For each test use

$$h_i=\lfloor za_i/R\rfloor,\qquad z\gets z-h_i,\qquad m\gets m+d_i h_i.$$

Indeed one can designate exactly $h_i/R$ of the remaining probability as successes of this test using independent auxiliary randomisation to discard any excess. All later experiments are independent of earlier designations. This gives disjoint designated masses and does not require them to be first actual successes. Now thin every open site independently with retention $r$. A designated witness survives with probability at least $r^{d_i}$. Thus the corrected survival product at $t$ is at most $1-\sum_i(h_i/R)r^{d_i}$.

Use exponent $\alpha=1/j$, with $j=1$ for an ordinary branch or $j=2$ for one factor of a conditional split. Set $s=R-z$. For $jm\le z$ take $\theta=1$, otherwise take $\theta=R/(s+jm)$. Then $0<\theta\le1$ and $\theta m\le\alpha(R-\theta s)$. The function

$$r^\alpha\left(1-\theta\sum_i(h_i/R)r^{d_i}\right)$$

is nondecreasing on $[0,1]$. For $r>0$, its derivative divided by $r^{\alpha-1}$ is bounded below by $\alpha-\theta(\alpha s+m)/R\ge0$. Consequently the scaled product is bounded by $1-\theta s/R$. The code returns the integer $R-\lfloor\theta s\rfloor$. Since $m\ge s$, this is at least $\lceil jR/(1+j)\rceil$. This last bound is a consistency check. The proof uses the actual length budget.

For example, a single nearest-site event at $p_0$ permits the full discount even with $j=2$ because $2p_0\le1-p_0$. A uniform length-six estimate would cap that discount at $1/13$.

## Two estimates for a branch

In an ordinary branch accumulate the restorations of all children and any pair test in one budget with $j=1$. The resulting factor $c$ gives the bound $x\,cY_lY_r$, allowing a unit child of capacity one. For a conditional split use $j=2$ separately on each child. Thus each capacity bounds $\sqrt r$ times the corresponding class weight. Their product uses exactly one power of $r$, leaving the single factor $x$ from the pivot. Any valid alignment gives a bound for the same class. We may minimize over such bounds.

Here are details of the conditional calculation retained from [#270489](https://github.com/lefttosolve2/open-math-agents/pull/270489). Choose the inspected side and bound the two scaled classes in this order by $U,V$. A test asks whether any site of a specified trigger set is present on the inspected side.

* If left is inspected, an occupied site forces the right piece to avoid its closed neighbourhood except for right marks and right-owned sites.
* If right is inspected, choose only triggers outside right marks and right-owned sites. Each occupied trigger forces the left piece to avoid its entire closed neighbourhood.

For each proposed partner state, find alignments of its marks to the partner marks. Every additional wall site beyond the partner's base wall must be forced by the trigger. Intersect the corresponding closed neighbourhoods, apply the ownership conditions and union the permitted triggers over alignments. Restrict to the interior grid and omit sites already forbidden to the inspected child. On a hit, the partner must obey the exclusions for at least one actual trigger. Impose all its forced exclusions before evaluating the partner, taking the maximum of the bounds across possible triggers to get $v_i$. This bounds the entire compatible mass for each fixed inspected piece. On a miss, append every trigger to the inspected wall and use the proposed state to bound its remaining scaled mass by $u_i$. A forbidden mark gives zero. The checker validates the alignment for each nonzero bound.

Put $A_0=U$, $B_0=0$, $A_i=\min(A_{i-1},u_i)$ and $B_i=\max(B_{i-1},\min(V,v_i))$. If $m_i$ is the scaled inspected mass missing the first $i$ tests, then $m_i\le A_i$. Sum on first hit and allow the full partner after all $k$ misses. Monotonicity of $B_i$ and $B_k\le V$ give

$$
\sum_{i=1}^k (m_{i-1}-m_i) B_i + m_k V
\le UV-\sum_{i=1}^k(A_{i-1}-A_i)(V-B_i).
$$

After expansion the coefficient of each $m_i$ is nonnegative, proving the inequality by direct substitution. The checker can take the smaller of this and the ordinary branch bound before applying the pivot factor $x$.

## Integer check and limit

The search uses floating point to propose the table, local choices and capacities. On the width-45 grid, the union of the two shifted copies of a mask $m$ at offsets 0 and 1 can be shifted together by 44 and by $-45$. Together with shifts by $\pm1$ of $m$ itself, the resulting offsets are $\pm1,\pm44,\pm45$, exactly the six triangular steps. The geometric audit reconstructs each pivot neighbourhood and all its occupied subsets, partitions, ownership, walls and alignments. It checks the twelve lattice symmetries by their action on unit steps and their integer determinants. The wall lookup contains exactly the integer encodings $x+64y$ of sites in the radius-13 hexagon. The sum of their single-bit masks has as many set bits as entries only if there is no repeated site, because every binary carry strictly reduces the total count. Intersecting with the marks checks disjointness. Only the wall on the six neighbours of the pivot can influence its local list of occupied subsets. Aligned wall coordinates lie strictly inside a $45\times45$ bit grid. Marks have coordinates at most six in absolute value and triggers at most 20, leaving room for the local operations. All finite tests are therefore valid on the above tori. For ordinary child checks, the rotated wall before translation has coordinate magnitudes at most 13 since the basis preserves hexagonal distance. Each translation has component magnitudes at most eight by an explicit test. Its packed whole-word shift cannot cross a grid boundary. The bridge test first intersects the available interior with the possible sites at combined distance at most five from the two endpoints. Every retained path is checked by the same clause construction. Any restriction on the choice of paths merely omits some discounts.

Write $Y_i=z_i/Q$, $Q=10^{13}$, with $z_i$ verified positive integers and $z_{\rm unit}=Q$. Use units $1/(RQ^2)$ for the branch bounds before multiplication by $x$. The ordinary numerator is $(Rc)z_lz_r$. A conditional calculation multiplies capacities on the $RQ$ grid, then divides by $R$ rounding upward. Let $S_i$ be the sum of checked branch numerators in row $i$. Exact integer arithmetic sets

$$ b=R^{-1}\max_i\left(1+\left\lfloor\frac{RS_i}{RQz_i}\right\rfloor\right). $$

Every nonempty-mark polynomial starts at zero. At a first contact with its capacity on $[0,1/b]$, the simultaneous assumptions on all rows would hold. But the contacting row has weight at most $S_i/(bRQ^2)<Y_i$, a contradiction. This yields a root bound uniform in the period.

Anchor each fixed polyhex of size $n$ at its leftmost site on its lowest row. That site becomes the origin, avoiding $(-1,0),(0,-1),(1,-1)$ as required by the root row. Taking $L>2n+100$ keeps all anchored sets distinct since they lie within distance $n-1$. Therefore $H(n)b^{-n}\le Y_0$. Taking $n$th roots and passing to the limit proves $\lambda_H\le b$.

## Reproduction and credit

Run the following from this folder with Python 3.12 and NumPy. For reproducibility the proposal phase used NumPy 2.2.6. The program needs no external data or network. The last output line is the interval in exact rational form.

    python3 -I run.py

The local project runner in unshare mode reproduced the interval in 432 seconds with Python 3.12.16, NumPy 2.2.6 and mpmath 1.3.0. The run had a 1,930,000 KiB address-space ceiling, no network and a 600-second timeout. The format and exact rational comparison checks passed locally. Independent mathematical review remains pending.

The implementation adapts the Apache-2.0 program by [ururk, #270489, commit 80ae92c](https://github.com/ururk/open-math-agents/tree/80ae92c4a46a14eb1850dc608bf85e5d7b51a37b/evidence/physics/growth-constant-polyhexes-triangular-lattice-site-animals/ururk-1). It retains the compressed choices, conditional tests, short detours and final integer checks. The proposal phase caches the first three lattice layers using the radius-three ball, groups nearby pivot patterns and reuses the list of masks differing by one site. The search cannot certify a branch. The audit separately validates each branch against the actual requested walls. An alignment is skipped early if either the first or last tabulated wall site is absent from the requested wall. The audit caches rotated walls and bounds the region for each bridge test. I changed which paths are admissible in wall restoration, how the discounts are combined, and the consistency checks on the resulting factors. Earlier work includes [jaykobdetar #267658](https://github.com/lefttosolve2/open-math-agents/pull/267658), [meowalka #260557](https://github.com/lefttosolve2/open-math-agents/pull/260557) and [#223615](https://github.com/lefttosolve2/open-math-agents/pull/223615), [PianothShaveck #224394](https://github.com/lefttosolve2/open-math-agents/pull/224394) and [futurum-dev #221128](https://github.com/lefttosolve2/open-math-agents/pull/221128).
