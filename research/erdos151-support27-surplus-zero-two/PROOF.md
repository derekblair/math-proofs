# Support 27: surpluses zero and two are excluded

Use the order-62, maximum-degree-12, no-free-13 branch of the
Erdős #151 reduction. Let F be a selected edge-minimal
triangle-Ramsey core of support 27 and let A be its total degree surplus
over eight. The [support-27 anchor recovery](../erdos151-support27-anchor-recovery/PROOF.md)
gives the ambient nonisolated link bound and excludes the cheaper
four-wing anchor. All F-edge codegrees are therefore 2, 3 or 4.
Call these low, middle and high, with L and H the numbers of low and
high F-edges. Seymour gives L≤H. With H=0, the
[book-degree-three theorem](../erdos151-book-degree-three-coloring/PROOF.md)
already excludes the minimal core.

The same support-28 scalar-cut atlas construction with k=27−p rather
than 28−p is valid: in the scalar active-anchor inequality the only
occurrence of the support size is through k, and the link and wing
hypotheses are supplied by the new R54 anchor recovery. The two exact
atlas modes regenerate the whole needed catalogue. At ordinary degree
eight and either A=0 or A=2 the atlas has seven types, each with zero
or two high slots. The high slots are independent and each sees at
least two low slots; if one sees four low slots then the chart has
six lows. Every ordinary chart has at least as many low as high slots.
The degree-nine atlas at A=2 has 53 types. The **ordered signed
adjacency rows** of both atlases exactly agree with the support-28
inputs to the [surplus-two proof](../erdos151-support28-surplus-two/PROOF.md).
The thresholds are different and are not used as an identity.

## No exception or just one

If all vertices are ordinary, count high–low adjacency pairs in all
F-links. Each high spoke meets at least two low slots, so this count is
at least 4H. No triangle can contain both of the high sides at their
common ordinary center. Thus either triangle containing a particular
low edge contributes at most one pair involving that edge, and the
count is at most 2L≤2H. Hence H=0, closing A=0.

More generally suppose only b is exceptional, and let h be its high
degree. The ordinary high slots yield at least 4H−2h pairs. As above
the upper bound is 2L+B, where B counts low edges joining two high
neighbors of b; a low edge can count once extra only for the triangle
with both high sides incident to b. Thus 2H≤2h+B. Each ordinary
high neighbor of b has a second high edge. Those second edges are
distinct: a shared edge between two high neighbors of b would give two
adjacent high slots at an ordinary center. Therefore H≥2h.
Also B≤2h from the degree-four cap in the link at b. Consequently if
h>0 each high slot at b meets exactly four high slots via low edges.
At every corresponding ordinary endpoint v, the high slot indexed by b
then sees four low slots indexed by those same low neighbors of v.
The chart therefore has six lows and two highs. Summing the local
low-minus-high counts, the h such slots' ordinary centers contribute
at least 4h, other ordinary centers contribute nonnegatively, and b
contributes at least −h. This contradicts 2L−2H≤0. If h=0 the same
inequality gives H=0. Thus a single degree-ten exception at A=2 is
excluded as well.

## Two degree-nine exceptions

All steps in the [support-28 degree-nine-pair proof](../erdos151-support28-surplus-two/PROOF.md)
after the opening reduction use only those seven ordinary and 53
exceptional chart rows, the codegree cap and L≤H with H−L divisible
by three. In particular the bridge counts, the adjacency exception
argument, the small/large overlap exclusion and the final twin-slot
contradiction never use the number of other ordinary vertices.
Identical signed chart rows therefore suffice to transfer each
inference. Run both exact correspondence orders afresh on the
regenerated support-27 inputs: the 3,178 partial correspondences and
40 numeric placements are unchanged, all in the same impossible
five-high template. That finishes A=2. Larger even A at support
27, other supports, and Erdős #151 as a whole remain outside this
result. No Lean verification.

Replay with `bash replay.sh` (the sibling support-28 source packet is
a dependency; its location can be overridden with `PRIOR_DIR`).
