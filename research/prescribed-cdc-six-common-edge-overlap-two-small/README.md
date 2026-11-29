# Single common edge, a (4,4) overlap-two endpoint, all exterior supports <=4

Consider a robust six-mark no-flow tree with a common edge of all six
label Steiner subtrees. Suppose the two exterior arms at one endpoint
have support of size four, and all four exterior arms at the two
endpoints have support of size at most four. At either endpoint its
two exterior supports cover all six labels; no other incident edge
can be common since each exterior support is proper. The common
intersection is therefore just this edge. The (4,4) support pair
must share precisely two labels. We exclude all such configurations.

As below, outside-arms profiles and paired cut envelopes come from
the established exact four-mark catalogue. Conditional on the
old robust unconstrained-relative five-mark theorem, no rooted
part of a putative obstruction can have a pure pair period:
merge that pair globally, solve the smaller robust quotient,
then restore the split using the period for the chosen stem.

## Geometry

Each endpoint support type, up to relabeling, is one of
A=(2,4) disjoint, B=(3,3) disjoint, C=(3,4) overlap one,
and D=(4,4) overlap two. Test the D side against A,B,C,D.
Fix one endpoint type and use all 720 label permutations
of the other D type, taking representatives modulo the first
unordered pair's stabilizer. This gives 4,3,8,8 representatives.
An independent Python implementation represents the same
equivalence by a 3×3 table of cross-memberships of labels in
(exclusive first arm, exclusive second arm, shared) on both
ends, modulo row/column exchanges when appropriate. It
checks all 23 representatives exactly.

## Exact profile and cut comparison

Compile an endpoint's entire six-coordinate fixed-stem physical
profile by choosing exterior stems 2 and 3, rotating the
profiles accordingly, taking all coordinatewise XOR products
and the global palette-swapped images. The sixth coordinate is
forced by the stem. Sum the paired cut contributions with the
exact clipped min-plus rule, using the same label assignment
in both exterior arms even at shared marks.

As in the both-overlap-one proof, use 201 same-support lower
color stencils as a first pass for all exact 9,011 literal
four-arm profiles. Each actual profile belongs to a single
chosen contained minimum in fixed order. Its stencil receives
a paired upper cut envelope at least every witness assigned
to the cohort. This mapping and all 201 envelopes were checked
independently in the both-overlap-one kit. A lower color
intersection or failure of even one upper cut safely discards
the entire cohort pair. For every surviving pair, expand
all actual Cartesian products of the two assigned cohorts.
For D this is done on demand rather than storing all 81,198,121
compiled endpoints. Index and cache by the lower pose; bounded
cache clears affect cost, not which pairs are evaluated.

There is one further sound cutoff. In a D endpoint, let K be
the pure period moving a color between its two shared labels.
For each child profile group points with the same collapsed
base after merging those two labels. Each fiber has at most
four restorations, as tested in the common fiber-menu kit.
If every nonempty child's fiber and every nonempty other-child
fiber have **full sumset after rotating to their chosen
palettes**, then every first-orientation endpoint fiber
is full, too. Indeed any realized output base comes from some
two child bases and their fiber product covers all four
restorations. The global palette involution preserves K,
so their union is still pure-K, already excluded in a no-flow
object. The safe cutoff discards 25,293,544 of the 81,198,121
possible literal D child combinations on a fixed label
orientation. Independent Python obtains that number from 387
child fiber families and verifies 1,053 literal positive
instances by explicit six-coordinate first-orientation products.

## Results and scope

The 23 geometry cases produce 58,352 lower-mask pairs passing
all relaxed cuts and needing expansion. After the proven pure
cutoff, the exact phase compares 5,710,863,900 cohort pairs.
There are 1,136,052,055 singleton-cut eligible comparisons,
and every one shares an exact physical color point. Thus
no candidate reaches the later cut checks.

Together with disjoint-small, one-overlap versus disjoint,
and both-overlap-one, this covers every single-edge common
intersection whose exterior arm supports all have size at
most four. It does not cover an exterior five-support arm or
arbitrary larger intersection. The case artifacts are pinned
in CASE-DEPENDENCIES.sha256. This is an exact C++ analysis with
independent Python checks and prior Lean input, not an
end-to-end Lean theorem.

Run the source-only replay with the adjacent exact four-mark
certificate shards, or pass their exact joined file.
