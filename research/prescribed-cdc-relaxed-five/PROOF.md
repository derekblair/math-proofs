# Relaxed five-mark theorem with up to two singleton 3-cuts

Let a trivalent tree have five nonempty groups of leaves. Require at
least four edges in every cut separating marked groups, except for
cuts isolating (or separating from the rest) any of at most two
designated individual marked groups, which need only have size three.
The marked quotient has a nowhere-zero four-flow.

This allows two terminal exceptions in
[the robust five-mark theorem](../prescribed-cdc-robust-five/PROOF.md).
It does not prove the all-bridgeless five-circuit theorem. The scopes
of the previous all-balanced-demand theorem and this zero-demand
relaxation differ; no relative-demand analogue is asserted here.

## Same finite closure; a weaker terminal screen

The exact zero-flux algebra, thin profiles and rich births are the
same. The only cuts now allowed to have size 3 isolate one of two
distinct marks. The cut filter still bounds every actual branch
conservatively, treating complementary partitions separately. At
a final split, check each pair of corresponding frontier values:
the two oriented sums must both reach 4, or must both reach 3 on
one of at most two singleton masks (including the complement of
the omitted fifth-bit singleton). If a pair can reach 4, there is
no need to spend an exception at that mask. These tests may accept
ghosts but cannot fail a real relaxed split.

Merging any two marks preserves the hypothesis, with at most two
remaining exceptions. A marked bipartition in the merge lifts to
one in which the two merged marks have the same side; isolating a
singleton before merging can remain an exception only when that
singleton survives. The prior
[relaxed four-mark flow result](../prescribed-cdc-four-bridgeless/README.md)
applies. Therefore the hereditary pure-pair symmetry escape
still holds. For any potential terminal split, if D=X+Y then
D must meet every K_ij (the stem color can be normalized by a
global palette change without altering zero demands). This is
weaker than demanding D+K_ij be full; the latter is not justified
by the relaxed four-mark existence theorem.

The exhaustive complementary-cut-frontier scanner revalidates
3,796 thin and generates 48,011 rich-birth profile orbits. Among
406,799,787 disjoint relative pairs its relaxed cut criterion
passes 28, and all 28 also satisfy the conservative pair-merge
screen above. Each has one rich side of size at least 188 and
one thin side. Only two of the 28 have a thin side bigger than
8: those sizes are 12 and 24. The remaining side profiles are
given literally in the included dump.

## Exact re-rooting eliminates the last 28 rows

The earlier argument gives three thin arms at a rich birth
of any actual counterexample: find a first rich birth, then
its other side cannot also be rich (no such terminal row).
If there is no rich birth, there is a thin/thin split, which
also has no terminal row. Re-rooting at each of the three
arms keeps the SAME underlying graph and its two possible
exceptional groups. Therefore the three splits must all be
among the literal 28 relative candidates.

There must be at least two arms of size above 8. Otherwise the
third arm faces the fork of two size-at-most-eight arms, hence
at most 128 points (two orientation images), less than 188.
The Lean file checks that reduction. Fix one of the two large
arms to a canonical representative by a common permutation
of all labels. It is one of two profiles; there are then 180
labeled large second arms and 395 labeled possible thin arms
overall. Build the exact observed split relation by applying
all 120 mark permutations to the 28 literal relative pairs.
Directly compute both-orientation fork profiles for every
remaining tripod, and require the three rotated splits to
belong to this same relation. Of 2·180·395=142,200 triples,
none even passes the first two rotations. This proves the claim.
Correlations between true cut values or exception labels across
re-rootings are not assumed; ignoring them only makes the screen
weaker. An independent Python direct-palette recurrence gives
the same conclusion.

Repo replay:

    lake env bash research/prescribed-cdc-relaxed-five/replay.sh

The relaxed frontier and exact re-root scan are C++/Python,
while the small size reduction is ordinary Lean. No full Lean
classification or unrestricted bridgeless conclusion.
