# Single common edge: all cases with at most one five-support exterior

In the six-mark robust marked-tree reduction, the two exterior branches
at either endpoint of a common edge have proper supports whose union
is all six marks. Sort each pair by its support size. The possibilities
are A=(2,4), B=(3,3), C=(3,4), D=(4,4), E=(1,5), F=(2,5),
G=(3,5), H=(4,5), and J=(5,5). Consequently 45 unordered endpoint
type pairs (with possible equal endpoints) require consideration. The
support size counts distinct marks, not the number of vertices in the
branch. The underlying rooted and cut reduction is as in the linked
sibling source packets, not a new set of problem assumptions.

All ten pairs made only from A, B, C and D are excluded. Subclasses are
[disjoint small](../prescribed-cdc-six-common-edge-disjoint-small/README.md),
[one (3,4)](../prescribed-cdc-six-common-edge-overlap-one/README.md),
[two (3,4)](../prescribed-cdc-six-common-edge-two-overlap-one/README.md),
and [at least one (4,4)](../prescribed-cdc-six-common-edge-overlap-two-small/README.md).

Every pair with exactly one five-supported exterior is also excluded,
for arbitrary exterior depth and all relative mark placements. Such a
pair has one endpoint A–D and the other E–H. The 16 source scopes are:

| Five-support endpoint | A | B | C | D |
|---|---|---|---|---|
| E | [case](../prescribed-cdc-six-common-edge-mono-mixed/README.md) | [case](../prescribed-cdc-six-common-edge-mono-mixed/README.md) | [case](../prescribed-cdc-six-common-edge-mono-overlap-one/README.md) | [case](../prescribed-cdc-six-common-edge-mono-overlap-two/README.md) |
| F | [case](../prescribed-cdc-six-common-edge-five-two-disjoint/README.md) | [case](../prescribed-cdc-six-common-edge-five-two-disjoint/README.md) | [case](../prescribed-cdc-six-common-edge-five-two-overlap-one/README.md) | [case](../prescribed-cdc-six-common-edge-five-two-overlap-two/README.md) |
| G | [case](../prescribed-cdc-six-common-edge-three-five-two-four/README.md) | [case](../prescribed-cdc-six-common-edge-three-five-three-three/README.md) | [case](../prescribed-cdc-six-common-edge-three-five-three-four/README.md) | [case](../prescribed-cdc-six-common-edge-three-five-four-four/README.md) |
| H | [case](../prescribed-cdc-six-common-edge-four-five-two-four/README.md) | [case](../prescribed-cdc-six-common-edge-four-five-three-three/README.md) | [case](../prescribed-cdc-six-common-edge-four-five-three-four/README.md) | [case](../prescribed-cdc-six-common-edge-four-five-four-four/README.md) |

There are four additional complete pairs:
[E/E](../prescribed-cdc-six-common-edge-both-mono-rich/README.md),
[E/F](../prescribed-cdc-six-common-edge-two-five-ends/README.md),
F/F for both [equal](../prescribed-cdc-six-common-edge-both-five-two-same-missing/README.md)
and [unequal](../prescribed-cdc-six-common-edge-two-five-ends/README.md)
omitted labels, and [J/J](../prescribed-cdc-six-jj-closure/README.md).

This records **30 of 45** single-edge pairs, including **26 of 26** with
at most one five-support branch. The 15 pieces not recorded as complete
all have at least two five-supported exteriors; some of those pieces
may have partially eliminated subcases. The conclusion is a scope map
over previously verified finite terminal procedures and written
reductions, with ordinary Lean checking particular supporting lemmas.
It is not an end-to-end Lean graph theorem. No case with a multiple-edge
common core or the full six-mark problem follows from this map.
