# Same singleton x at both 1+5 ends, three-mark middle: narrow theorem and exact obstruction

Take a robust six-mark literal trivalent tree having two common
edges, both endpoint exterior partitions (1,5), and the same x
singleton at both. Suppose the middle twig is supported on x,y,z
and its scalar profile at x omits the stem colour A. Then there
is a genuine flow; the cap star reduction does not extend to
arbitrary scalar-full three-mark twigs.

## Narrow positive theorem

As in the analytic support-two proof, the pure two-mark translation
period already lifts the ordinary robust five-mark theorem. In a
hypothetical residual noflow ignore such original physical twigs.
The original cut isolating x is at most two endpoint stems plus
the pinned middle cost with outside pin OFF x, so c_x(0)≥2.
These conditions select three labeled exact states of the established
ordinary four-mark cap catalogue after restricting support to x,y,z.
No multiplicity bound is used. All 372 support-three states are
read from the pinned exact catalogue; the 12 candidate physical
caps support at most y,z. The matching cap for each qualifying
middle state is a real ordinary rooted branch with exact profile
equal to the middle's x-zero fiber.

Replace the whole path gadget with a true five-mark central
fork between the original two full five-arms and this rooted
cap on {y,z}. At each cutoff and central pin s, give all three
original path vertices that same pin. Choose which side x is
on; both original monochromatic endpoints cost 0 or 2 in total
depending on whether x agrees with s. The resulting minimum (over
the two placements of x) plus each arm's external pinned cut is
a valid upper bound on the original cut, and thus is at least
four. The exact selected cap cut is always at least the clipped
value of that middle-and-x-arm bound. Clipping at four preserves
thresholds; in particular none of these can make a true
reduced cut of size under four. Thus the new five-mark graph is
robust. Its flow has distinct raw arm stem colors a,b, with the
cap carrying r=a+b. As in the support-two case, put b,a on the
original two path edges, r on the two mono x stems and the
middle stem. The exact cap x-zero fiber supplies the allowed
loads of y,z. Mono x contributions cancel. This lifts the new
flow without changing any of the other marker loads.

## Literal counterexample to unrestricted single-star robustness transfer

Use x=0,y=1,z=2. Write comb for the right-associated rooted tree
and fork for its literal binary node. Take both raw five-arms
U = fork(E, fork(K, E)), where E=comb([3,4,5] repeated three
times) and K=comb([1,2] repeated three times). Both outer
singleton twigs are exact x. The middle is comb([2,0,0,2,1,1,1]).
Join the two stems of leftHalf=fork(fork(U,0),middle) and
rightHalf=fork(U,0) at the last common edge.

The exact minimum over all 31 marker cuts is four, with all
outside assignments optimized by paired cut DP. Both U have
paired cost (1,2) at the visible cut {1,2}. The original middle
twig has exact paired cost (2,2) at x, and its normalized load
profile has width ten. If a single central fork with third arm
on labels {1,2} were used instead, at that visible partition
fix the fork outside {1,2}. Each U then contributes one, and
any such third arm at most one (cut its stem). Thus the original
is robust while this surrogate is not. The original has 384
exact balancing profile contacts, so this is NOT a noflow
counterexample. Lean verifies these exact cuts, widths, and
contact counts, separately from the finite catalogue test.

Replay: python3 check_caps.py four_mark_16digits.txt (original
pinned four-mark cap table) and lean Fixture.lean (Lean 4.27).
