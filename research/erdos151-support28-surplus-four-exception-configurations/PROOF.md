# Support 28, surplus four: three exception configurations are excluded

Use the order-62 K4-free maximum-degree-12, no-free-13 branch,
with an edge-minimal triangle-Ramsey core F of support 28 and
degree surplus four over eight. The following configurations are
excluded:

* the three exceptional vertices (degrees 9,9,10) independent in F;
* those three exceptional vertices spanning a triangle in F;
* the four degree-nine exceptional vertices independent in F.

These conditions are on F, not the ambient graph. The one-edge
and two-edge-path graphs in the triple, and nonempty exceptional
graphs in the quartet, are not excluded by this packet. This is
a written and finite argument, not Lean or the full Erdős problem.

## Local transfer on the enlarged support-28 atlas

Rebuild the atlas using the [support-28 scalar cuts](../erdos151-order62-support28-surplus-bound/PROOF.md).
It has 7, 53, and 567 types at the actual degree-eight, nine, and
ten parameters. Use the [protected R47 two-wing-pool cut](../erdos151-support29-independent-three/PROOF.md#exact-local-threshold-and-ordinary-low-slots):
at an active center of F-degree d_e, two high slots with at least
13−d_e common link-neighbors would give three independent anti-wings
on the center's side and two on the other side, including a protected
high wing. The cited R47 residual contradiction does not depend on
the size of the whole F support, only the order-62 ambient problem
and actual F-degree at least eight on active vertices. A high edge
is saturated in G by the support-28 ambient link bound, so every
anti-pool and kept type argument still applies. Accordingly we
discard exactly these local high-slot-overlap configurations.

The enlarged protected catalogues have 49 and 384 types at degrees
nine and ten, not the support-29 counts 46 and 121. Their high caps
remain 3 and 5. All three-high degree-nine links induce at most
one high-slot edge, and exactly two such rows have no low slot,
with zero and one induced high edge respectively. The seven
ordinary links are unchanged. The two scripts recheck the old
ordinary slot-intersection, matching and parity properties
literally on these inputs; the four-parent capacity ledger again
has 499 labeled rows.

The [independent triple proof](../erdos151-support29-independent-three/PROOF.md)
uses only these ordinary slot facts, the high caps, the absence of
a three-high zero-low path at a degree-nine parent, and the general
three-exception bridge obstruction and incidence budget. Its
group-size bound and written receiver parity contradictions do
not use the count of other degree-eight vertices. It therefore
excludes the independent triple here. Likewise the
[independent quartet proof](../erdos151-support29-independent-four/PROOF.md)
uses only those ordinary slot facts, the cap of three with at most
one induced high-slot edge at each extraordinary center, and the
same 499-row capacity ledger. All its hypotheses transfer.

## The triangular three-exception terminal

In the triangular exceptional case, the R47 keep-wing inequalities
and bridge count arguments in the [earlier triangular proof](../erdos151-support29-exception-triangle/PROOF.md)
use only the ambient order, book cap, active degree data and ordinary
types. In particular the count that all ordinary neighbors of an
exception see no more than two exceptions follows from K4-freeness,
not the support size. The only surviving status has one high, one
middle, and one low exceptional edge, with all ordinary spokes
middle. Both the high and the low meet the degree-ten exception,
by handshaking on the links of the two degree-nine exceptions.
The ordinary chart must therefore be cubic and is the sole Wagner
row in this atlas. This does not use any Wagner-cone uniqueness.

The same signed chart amalgam enumerates all placements of the
other exceptions in each literal linked graph, preserving all
shown edges and nonedges, equates the known common positions
by all bijections, and uses literal fixed-exception signed graph
isomorphism. The augmented catalogue yields respectively 8, 2 and
4 marked charts, then 768 alignments and 20 distinct 19-vertex
seeds. Completion to support 28 via exact ordinary Wagner chart
placement is replayed with propagation and without it. The two
runs have 13,423 and 23,054 nodes, maximum width 23, zero caps
and zero full completions. The Fano-flag positive control still
passes. This excludes the triangle.

Run `bash replay.sh`, using the sibling
`erdos151-support28-surplus-two` source for fresh atlas generation
(or override its path with `PRIOR_DIR`).
