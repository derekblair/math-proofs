# Partial unsigned exclusion of rank-two local symmetry in order 12

This is a complete nine-action census for a rank-two elementary abelian
subgroup of the vertex automorphism group of a K12 one-factorization,
and a complete unsigned exclusion of six of those nine actions as a
derived one-factorization of an order-12 elation semibiplane. Four
actions have no invariant one-factorizations at all; for another two,
all 337 normalizer representatives fail the necessary rooted test.
The remaining three action classes have 13,341, 4,349, and 1,164
marked normalizer representatives and are not scanned here. There is
no claim of a complete rank-two, arbitrary involution, or order-12
existence exclusion.

## Exhaustive action classification

A nonidentity involution in a K12 one-factorization fixes at most
four vertices ([Seah and Stinson](https://doi.org/10.1090/S0025-5718-1988-0929557-1),
Lemmas 4.2–4.3). Briefly, if the involution with k transpositions fixes
f>0 vertices, every fixed-vertex edge is in an invariant matching and
each invariant matching pairs fixed vertices among themselves. Exactly
f−1 matchings are invariant. Their moved vertices must be matched
internally, hence f−1≤2k−1 and k≥3. If k=3 each of five invariant
matchings must use at least one of only three transposition edges,
because the remaining transposed pairs must be paired two at a time.
No edge can occur twice, so k=3 is also impossible.

For G=F2², a vertex orbit of an abelian action is the regular quotient
G/K, where K is the stabilizer of any of its vertices. Subgroups are the
trivial subgroup, three lines, and G. Write a for the number of regular
4-orbits, m_i for the number of 2-orbits with line kernel i, and c
for the number of singleton orbits. Then
4a+2(m_1+m_2+m_3)+c=12, and c+2m_i≤4 for each i. These inequalities
exactly characterize the allowed actions before requiring a factorization,
and imply faithfulness. In particular c∈{0,2,4}. As GL(2,2) induces
all permutations of the three lines, we may sort the m_i. Direct
histogram enumeration and independent full subgroup-multiset recursion
give the same 19 labeled histograms and nine normalized shapes.
Lean replays both counts and the exact sorted list without axioms.

## Counting all marked group-invariant factorizations

Enumerate the 10,395 perfect matchings by pairing the least unpaired
vertex with each available mate. For each action take all the orbits
of perfect matchings. An orbit is eligible if its matchings are
pairwise edge-disjoint. An invariant one-factorization is exactly an
exact cover of K12 by the unions of eligible orbits. As each of these
unions consists of full graph edge-orbits, use edge-orbit bitsets.

For an uncovered edge-orbit choose the eligible mask containing it,
if disjoint from already covered edges. Memoize counts of all
completions of each remaining mask. If distinct eligible orbit sets
give the same support, retain their multiplicity in the recurrence.
This counts fully labeled covers without replaying their millions
of paths.

For normalizer orbits, a normalizing permutation induces a single
GL map of G, sends each vertex orbit to one with its transformed
kernel, and chooses the image of its base point in that target
orbit. These data yield all normalizer maps. Common G-translations
act trivially on the matching-orbit IDs; in any event it suffices
to keep the distinct induced permutations on eligible orbit IDs.
The resulting finite permutation group H is used in Burnside's lemma.

For each h in H, a fixed exact cover must be a union of cycles of h
on the eligible orbit IDs. Its cycles are eligible iff their constituent
support masks are pairwise disjoint. Count exact covers from these
cycle masks by the same recurrence, retaining multiplicities.
The Burnside average gives the number of normalizer representatives.
A second implementation generates all orbits and normalizer maps
using explicit cosets, counts on the 66 physical edges, and uses
a different recurrence and edge order. Both give all the following
values; peak memo table size of the first replay is 6,473 masks.

| Type | Orbit shape and line multiplicities | Eligible matching orbits | Labeled covers | Marked normalizer reps | Unsigned root status |
|---:|---|---:|---:|---:|---|
| 0 | 4+4+4 | 399 | 7191936 | 13341 | Not scanned |
| 1 | 4+4+2+2, equal lines | 327 | 410112 | 4349 | Not scanned |
| 2 | 4+4+2+2, distinct lines | 345 | 0 | 0 | Impossible already |
| 3 | 4+4+2+1+1 | 249 | 0 | 0 | Impossible already |
| 4 | 4+4+1+1+1+1 | 327 | 41472 | 104 | All fail |
| 5 | 4+2+2+2+2, (2,2,0) | 315 | 80640 | 1164 | Not scanned |
| 6 | 4+2+2+2+2, (2,1,1) | 329 | 0 | 0 | Impossible already |
| 7 | 4+2+2+2+1+1, (1,1,1) | 171 | 0 | 0 | Impossible already |
| 8 | 2+2+2+2+2+2, (2,2,2) | 347 | 92160 | 233 | All fail |

These are representatives with a marked group action, not counts of
unmarked factorizations across all nine types. The size-13341 row also
agrees with Case 78 in Seah–Stinson Table 3, where the marked group is
generated by two fixed-point-free involutions and their product is
fixed-point-free. This agreement is not needed for completeness.

## The 337 complete rooted checks

For types 4 and 8 only, explicitly enumerate all labeled covers and
retain the lexicographically least matching-orbit set from each
normalizer orbit. An independent checker reconstructs all representative
orbits, verifies that each is valid and disjoint from the others,
and sums their sizes to the independent total 41472 or 92160.
Thus the representatives cover these two action types exhaustively.

The unsigned elation quotient in
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf)
has 12 row and 12 column classes with 6×6 permutation blocks.
Fix a root row; its twelve incident columns, one per class,
are graph vertices. Each row outside the root class has two such
columns, and each pair determines a unique row, so these 66 other
rows are the edges of K12. Each outside row class defines a
perfect matching or edge color. For each deleted vertex j,
the five nonroot columns of class j partition K12−j into
rainbow 2-factors. This is because each meets each root column
k≠j twice and uses exactly one edge row of each color. A nonroot
column also has one incidence in the root row's class (an anchor).
Distinct-class nonroot columns meet in exactly two rows, one a
common anchor iff their anchors agree. Thus for any two deleted
classes the factor intersection table must have rows and columns
permuting (1,2,2,2,2). No assignment of anchors is assumed by the
test, much less that the local G-action preserves the chosen
partitions.

Enumerate the rainbow factors of each deleted class by picking one
edge per color with degree at most two, which is exactly degree
two at completion on eleven vertices. Exhaust all partitions by
branching on a factor through an uncovered edge. In both scans
regenerate the domains for deleted vertices 0,1,2 separately,
even when they have unequal sizes. An actual quotient would give
compatible pairs 0→1,1→2,0→2 simultaneously. These two scans use
different physical edge indexing and branch orders.

Type 4 has 54,500 local factors, 19,476 local partitions,
4,691,704 tested pairs, 1,150 admissible links, and 216 two-step
paths. Type 8 has 117,334 local factors, 70,420 local partitions,
119,308,624 tested pairs, 4,524 links and 1,006 two-step paths.
Each sum counts factors and partitions at deletion 0; for both types
deletion 1 is in the same vertex orbit and has the same domain size.
None of the 1,222 paths closes across 0→2.

Therefore if a surviving local group contains a rank-two subgroup,
that subgroup acts with no singleton orbit and has a regular
4-orbit (the three unscanned rows). Its three involutions have
0 or 4 fixed vertices and at least one is fixed-point-free.
This conclusion concerns only the rank-two subgroup, not rank-one
local groups, the entire quotient, or a projective-plane collineation.

Run `sh replay.sh` with Python, C++17 and Lean on an isolated
workspace TMPDIR. Lean is only the finite shape arithmetic;
the Burnside/dynamic circuits and unsigned incompatibility
are reproduced by the independent source programs.
