# A shorter spacing for the five-term product tail

Let the certified zero fiber be any five-term-progression-free set in the integer interval [1,N]. Use the last row of the free-leading-digit five-term certificate as the seed for every nonzero fiber. Let w be its support width (largest endpoint minus smallest), and let c be its guaranteed cardinality under a cardinality-maximizing shift. An affine image places this seed in [a,a+w], where a=floor((N+1−w)/2). Take T=2w+1. Let J contain the nonnegative integers whose base-five expansion has at most 128 digits, all from {0,1,2,3}. For each j in J other than zero, translate one entire copy of the seed, or its reflection in [a,a+w], by Tj. Choose the orientation with greater harmonic mass.

## Exclusion of five-term progressions

The supports are disjoint, since T>w and T+a>N. On a progression contained in the positive fibers, each second difference in the offset coordinate is a multiple of T of absolute value at most 2w. Hence the indices and offsets are ordinary progressions. An ordinary five-term progression in J must be constant, because after stripping off the common low digits its first nonzero difference modulo five would force all five residues to appear. Constant indices put the progression inside one admissible fiber.

For a mixed increasing progression with difference d, all its zero-fiber terms come first. Write r for their number, and consider the following cases. All numerical inequalities below are checked by integer arithmetic in the accompanying program.

- If r is three or four, then d≤(N−1)/2. The first term in a positive fiber would be at most N+(N−1)/2, less than T+a.
- If r is two, the last three positive terms have affine indices and offsets, by the second-difference argument. Write q for their index difference. Disjoint ordered fibers give q≥0. If q=0, then 2d≤w, whereas the first jump from zero fiber to positive fiber has size at least T+a−N>w/2. If q≥1, the offset difference e satisfies |e|≤w/2, so d=Tq+e≥T−w/2>N−1, impossible for the two zero-fiber terms.
- If r is one, the four positive terms have affine indices and offsets. Let j₀ and y₀ be the one-step integer extrapolations of these two progressions. The original first term equals Tj₀+y₀, and a−w/3≤y₀≤a+4w/3, since the four offsets lie within an interval of width w. If j₀≥1 the first term exceeds N. If j₀≤−1 it is below 1. Thus j₀=0. The five indices would form a nonconstant ordinary progression in J starting at zero, a contradiction.

## Harmonic mass

For a fixed positive index j, the two reflected denominators corresponding to a point have average Tj+a+w/2. Convexity proves that one orientation of the full fiber contributes at least c/(Tj+a+w/2). For a group of indices with the same length and five leading digits (all leading digits at shorter lengths), write j=u·5ʳ+v. There are 4ʳ choices of suffix, with mean 3(5ʳ−1)/8 and maximum 3(5ʳ−1)/4. Substitution of the maximum gives a conservative lower bound, while substituting the mean and applying convexity gives a stronger independent inequality. All group contributions round down at scale 10⁶⁵.

The joint verifier uses the larger guaranteed cardinality from the union of the two safe radius bins in the final row, with a uniform cyclic shift. It records both numerical tail estimates in its output and uses the smaller one.
