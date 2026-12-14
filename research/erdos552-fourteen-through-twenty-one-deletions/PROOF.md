# Exact four-cycle extremal counts from fourteen through twenty-one deletions

Let M=q(q+1)²/2 and fix r in the following table. For all sufficiently large even q, every C4-free graph on q²+q+1−r vertices has at most M−rq+s_r edges. For powers of four this bound is exact.
```
r       14  15  16  17  18  19  20  21
s_r     15  17  20  22  25  27  30  34
```
This does not assert attainability at other even q, a classification of equality graphs, or a full Ramsey resolution.

## Unrestricted upper bound

A contender at or above M−rq lies in an orthogonal polarity restriction by [fixed-order stability](../erdos552-fixed-order-polarity-stability/PROOF.md). We apply the [attachment partition envelope](../erdos552-exact-nine-through-eleven-deletions/PROOF.md): a deleted absolute points, nucleus indicator ν, b=r−a−ν free nonabsolute points, k of them attached to the a chosen absolutes, and attachment fiber sizes g. The objective is m+k+νa−b−ν, with m the free-core edge count. Between fibers there are partial matchings because each fiber's vertices are independent and pairwise at distance at least three in the core. Unattached vertices see at most one member of each fiber. We use the known small values E(b) of [Clapham–Flockhart–Sheehan](https://doi.org/10.1002/jgt.3190130107) through order 21; the exact integer program prints every profile maximum. The raw envelope matches the table except at r=15 and 19, where it is higher by one.

At r=15, the exact fiber-envelope replay permits a score of 18 in only two ways:
- No nucleus, three triple fibers and three unattached core vertices, with 21 core edges. The three fiber joins must all be perfect matchings (nine edges), each unattached vertex must hit one point in each fiber (nine edges), and the unattached vertices must form a triangle (three edges). These necessary choices have no C4-free completion in the small literal enumeration below.
- Nucleus present, fibers (3,2,2,2) and one unattached core vertex, with sixteen core edges. Every pairwise matching bound and the unattached-vertex degree bound must be saturated. The three size-two fibers then form a two-sheeted cover of a triangle, either two triangles or a six-cycle, and the unattached vertex sees a point from each size-two fiber. Among these three neighbors two lie in the same triangle or in the same parity half of the six-cycle, so have a common neighbor. A C4 follows, independent of the size-three fiber.

At r=19 the only score-28 profile has nucleus present, four triple fibers and two unattached vertices, with 27 core edges. Again every bound is saturated: the six fiber joins are perfect (18 edges), each unattached vertex sees one vertex from each fiber (eight), and the two unattached vertices are adjacent. This exact case has no C4-free completion.

For both literal census cases, label the three sheets of one triple fiber arbitrarily. Label each other triple fiber along its perfect matching to that first fiber, so each such matching is the identity. Every remaining perfect matching is independently any of the six permutations. Exhaust those, include the mandated clique on the unattached vertices, and choose each unattached vertex's neighbors independently from each fiber. While adding an edge, discard it if an existing three-edge path between its endpoints would close a C4; all deletions are hereditary pruning. This normalization loses no choice in either case. There are six C4-free matched cores in the three-fiber experiment and fourteen in the four-fiber experiment; none admits the required attachments. Both obstructions work without any field assumption.

## Explicit lower bounds in powers of four

In the classical dot-product polarity, write free nonabsolute points as the nucleus plus nonzero vectors v in the two-dimensional sum-zero space. With basis (1,1,0),(1,0,1), the adjacency test on the free vectors is det(v,w)=1, and an absolute neighbor is the direction of v. When GF(4) sits in GF(q), the fifteen rational nonzero vectors yield a literal subplane core. Exhausting its 2^15 subsets gives attaining configurations for all eight offsets. For these offsets the certificate uses the nucleus, all five rational absolute directions and one specified free subset of size r−6. The replay lists each subset, and its score is its number of core edges plus 4 (the five nucleus edges minus the nucleus itself, since every free point's own direction is present). Each GF(4) equation and inequality is unchanged after field inclusion. This supplies witnesses, not an assertion that the ambient maximizing restrictions must all lie in an order-four subplane.

The Bash/Python replay checks the exact partitions, saturation case censuses and finite-field witnesses. The result uses analytic stability, the C4 edge-count table and finite exact checks. It has not been verified end-to-end in Lean.
