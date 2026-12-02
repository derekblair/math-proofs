# Max-nine residual: a lower-quota failure or a one/two-heptagon marked bridge

Assume a finite simple connected cubic core with a polyhedral cellular
projective embedding and face sizes 5–9. Mark vertices for arbitrary
partial triangle truncation and assume no 8-, 16-, or 32-cycle results.
Write `Fm` for a face size class F with m marked vertices: P,H,B,O,N
have sizes 5,6,7,8,9. A smaller neighbor has size 5/6; a larger neighbor
has size 7–9. Then at least one of the following holds:

1. A nonagon N0 or N1 has a nonempty smaller neighborhood of lower
   faces (P0/P1/H0) and has at least five larger neighbors.
2. A nonagon N3 is joined to a lower smaller face P0, P1 or H0 by
   a shortest induced dual path with one or two interior vertices,
   all unmarked heptagons B0. This N3 either has only H4 smaller
   neighbors or has no smaller neighbor. In the former case the
   first B0 is at least two seats in from each end of its larger
   run in the cyclic N3 link.

This is a necessary condition, not a resolution of unrestricted max-nine
or of Erdős–Gyárfás. The finite kernel is exact Python, not Lean.

## Prior inputs

The unrestricted face/edge palette, including exclusions P4/P5/H3/B2
and N8/N9, is as pinned in the quota-four/no-mixed packets. The
unrestricted smaller-neighbor homogeneity and previously excluded
near-end B0 cases are in
`183410037c57d6602f1d7d0c9a1e23e948bab7499a9117d3c913dd6b9527c69e`;
the quota-four local proof is in
`b2b48eb939cb62544e11d195b2f1bbdd6ae50b801cd217436075c9d37eb2ff14`.
In particular that proof excludes all larger contacts of a lower
nonagon with at most four larger neighbors if all lower nonagons
have quota at most four: a lower N1 is impossible in that range,
and the remaining exact lower N0 tests permit arbitrary large labels
on neighboring faces without assuming those neighbors' quotas.
The separate, earlier six-consecutive-B0 fan centered on N0 is
quota-independent; its source is in
`9010bb3c3072230b7750d956e4fb39382840c600961f03d40c0b45d64abe8c95`.

## Recolor B0 components, not the whole large induced graph

Assume (1) is absent. All nonagons with lower smaller neighbors are
N0 and have only smaller neighbors. Keep these low along with the
original low smaller faces. Assign all other nonagons high, including
nonagons with no smaller neighbors. Consider the graph induced by
B0 faces in the dual. Recolor high each component incident to any
high N. If none of these components sees a low smaller face, there
is no low–high edge between nonoctagons: remaining B0 have no
edge to recolored B0 by definition, isolated low nonagons have only
smaller neighbors, high nonagons have no low smaller neighbors by
their definition and homogeneity, and the remaining smaller/heptagon
contacts are as in the palette. Upper smaller H4 and upper heptagons
B3/B4 retain their high colors.

Run the pinned high-proxy octagon localization, defining J as the
octagons touching the still-low nonoctagons. Outside J assign all
other octagons high. There is no low–high edge in the complement
of J. J still consists of O1/O2; all low flank types remain among
P0/P1/H0/B0 because low N are isolated among larger faces. The
high flank faces are not selected, and the size requirement for
unselected full dual vertices in disk arguments is only degree ≥5.
So the argument works with the subset of the original lower heptagons
still low, and with the recolored B0s acting as high proxies. See
`a9a069ca0f25a4c5fe126d17a46764d254f2fc8b738e243b53ea97a385dc038e`
and the one-larger-neighbor transfer. It eliminates J. Connectedness
and existence of low pentagons by Euler then rule out any high face.
With all octagons and high N gone and the remaining N unmarked
and meeting only P/H, the pinned isolated-nonagon finish contradicts
avoidance. Therefore some recolored B0 component sees a lower
smaller face, giving a path from a high N to that lower face with
all internal vertices B0.

## A high N0 cannot begin this bridge

If N0 has high smaller neighbors, those are H4. The prior exact
unrestricted N0/H4/two-larger prefix forces every larger run
adjacent to H4 to be singleton. Thus any incident B0 would meet
an actual H4 flank, forbidden. Consider instead an all-large N0.
The pair palette permits no O1 or N0 at a neighboring slot, and
among all larger slot labels permitted at N0 only B0 and N3 are
compatible with B0. If B0 occurs, a cyclic run has length 1..5
by the previously replayed six-B0 fan. Its two different outside
neighbors are N3. The two flanks are distinct because a simple
nine-link with a run of length at most five has two different
outside slots.

For run lengths 1,2,3, test the selected consecutive face words
N3,B0^r,N3 around N0. For run lengths 4,5 test only the prefix
N3,B0^4. Their first two rim seats meet in an actual triangular
dual facet with the N0 center; the corresponding primal patch
has a single common corner and specified gaps of face-size minus
two. The N3 seed marks are any three of its perimeter vertices
outside the unmarked N0 and B0. At every next slot the face is
distinct by simplicity of the link and is attached at the known far
corner of the central face/last-face edge. For every optional prior
contact choose one available unique shared edge, then all edge
orders/orientations, admissible positive or actual zero gaps and
all compatible marks. No extra vertex identifications are possible:
two faces touching at a cubic corner share an edge there. If a
different already-selected face occupies the next aperture, no
valid next distinct face can be added. The pair prefilter is only
the exact pair perimeter interval test. The actual generated
patch graph is searched for every core simple cycle up to length 32.
The replay checks tested/surviving terminal counts 5,600/0,
17,120/0, 46,080/0 and 2,760/0 respectively.

## The bridge has length at most three edges

N1 and N2 cannot meet B0 by the pair palette, and the high N0
case just closed, so an endpoint incident to the recolored B0
component is N3. Choose a shortest path among all such N3-to-lower
paths whose interiors are B0; it is induced. There is no direct
N3 to lower smaller edge because of the pair palette. Any induced
dual path here yields a single disk with simple boundary in the
core: adjacent faces meet in one edge, nonadjacent faces cannot
meet even at a vertex (at a cubic corner that would also give
a shared edge), so sequential attachments are one whole edge
and no other intersection. Its boundary length is the sum of
face sizes minus twice the number of path edges, and marks on
that boundary are exactly the marks of its selected faces when
all intervening faces are B0 and the two bookend faces are disjoint.

Four B0 following N3 already give boundary length 29 with three
marks, lifting to 32. Exactly three B0 followed by a lower face
gives boundary length 27 or 28, with three or four marks; in each
permitted combination its interval contains 32. Thus only one or
two B0 remain. If N3 has any smaller neighbors, all are H4 and
previous exact hidden-B0 flanks exclude the first two seats at
either end of its larger run, completing the claim.
