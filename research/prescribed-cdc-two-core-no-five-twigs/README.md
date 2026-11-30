# A support-five side twig closes the two-core-branch path

Consider an actual six-mark common-core path starting at a full/full
seed and ending against a full opposing branch. If there is a full
side arm and a distinct support-five side arm along the path, then
the quotient has a nowhere-zero Klein flow. The arms may occur in
either order and have arbitrary gaps. Thus after the earlier
two-full-plane theorem, a hypothetical no-flow core with exactly two
branch vertices has no support-five proper offarm on a path joining
those vertices and extending to a common terminal edge. The present
result does not solve the six-mark conjecture or all support-four
variants.

## Prescribed physical coalescence and exact certificate

Fix an omitted mark i and two other distinct marks u,v. Every actual
full-six A-rooted trivalent branch admits a proper coloring with
two completed B/C paths whose nonzero marker-pair directions are
distinct, such that coalescing both pairs puts i in a group with
another mark but leaves u,v in different groups. Coalescence means
take connected components of the two selected pair edges on the six
marks. The previous Coalesce Lean certificate verifies the resulting
kernel is exactly the two-direction span.

Relabel to i=0, u=4, v=5; there are 54 useful unordered pair-of-pairs,
checked by the exact two-edge contraction rule. The rank-failure
finite search is the same closed/open physical path recurrence as the
previous two-full-plane packet. The new success predicate is existence
of one of those 54 useful pairs in the set of completed path edges.
For each failing edge subset E, its future-neighborhood N(E) consists
of exactly the single pair-edge types which would make a useful pair
with some edge of E. Goodness under union of two failing edge sets
is determined by their two neighborhoods: it holds precisely if some
edge of one set lies in the other's neighborhood. Failure equivalents
with equal neighborhoods may be represented by one literal edge subset,
since union with any future set has equivalent success and failure
neighborhood is the union of the two neighborhoods. Larger neighborhoods
dominate smaller ones for existential future success. These principles
are explicitly checked for arbitrary symmetric compatibility relations
in Neighborhood.lean.

There are just six failing neighborhood classes. The producer uses
maximal neighborhoods, getting 93 both-fail and 311 open-fail
orbits, with 18,332 generation joins and 103,770 full-support
terminal probes, none closed-fail. An independent implementation
retains ALL attainable failing neighborhood types at each endpoint
(including dominated ones), uses a precomputed type product, and
finds 290 and 734 orbits, 194,573 generation joins and 737,161
full-support terminals, also all successful. It explicitly checks
6,216 representative algebra combinations. A literal independent
physical coloring oracle tests all 2,520 omit-one/avoid-pair
assignments across 42 distinct-six rooted shapes.

## Why any support-five twig then lifts a second plane

In a support-four A-stem branch, failure to have two independent
completed B/C paths is already known to force disjoint 2+2
top child supports. Moreover each of those two-support children
must itself split into two monochromatic children. Indeed if one
such child has a two-support proper child, give the latter stem A
and let its sibling carry the open stem path. A two-support A-rooted
branch has some crossing B/C path by the exact scalar high-span
fact. This internal path has a pair within its side of the top
2+2 split, independent of the top joined B/C path across the
two sides. Conversely if both two-support top children each split
into mono children, their open colorings have no completed crossing
path and the root join adds only one. This sharpens the description
of the only four-support failure shape.

Let the proper offarm miss mark i. Coalesce a plane from the full
offarm that absorbs i, so the proper arm sees all four groups.
If its top child supports overlap, overlap persists. If they split
as 1+4, the smaller still has only one mark. In both cases the
projected arm has a plane because it is not a 2+2 failure. For
disjoint 2+3 top split, look at the two children of the three-support
branch. If they overlap, coalescing cannot make them disjoint mono
of different groups, so the sharpened four-support failure is
again impossible. Otherwise their supports split 1+2. For u,v in
that two-group child, use the checked prescribed-plane rule to
keep u,v distinct while absorbing i. The coalesced three-support
side cannot then have two mono children, so the coalesced proper arm
still has a plane. Lift its actual coloring before coalescence; its
two switching directions are independent modulo the first plane.
Their combined rank-four variation along the persistent output
axis gives contact by the prior full/full-seed conditioned quotient
theorem.

The stronger shortcut "coalesce so the 2+3 top child supports
overlap or are not 2+2" in general fails: a literal six-leaf tree in
geometry.py falsifies it. Using the actual shape of the projected
children is important. Nor does the result generalize to support4
using only these guaranteed switching planes: the literal full
arm ((0,1),((2,3),(4,5))) has at most two completed independent
paths, and support4 ((2,3),(4,5)) at most one. This is a limitation
of the switch-count route, not a no-flow example.

## Replay

Run LEAN=/path/to/lean ./replay.sh using C++20, Python 3 and Lean
4.27.0. Lean verifies the semantic neighborhood dominance lemma,
not the C++ failure-cone census. No generated tables or external
data are required.
