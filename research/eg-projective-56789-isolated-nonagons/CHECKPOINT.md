# Projective cubic maps with faces 5–9: exact palette and isolated-nonagon closure

This is an internal research checkpoint. No priority or external release
is claimed. The statements use finite simple connected cubic cores,
polyhedrally and cellularly embedded in the real projective plane,
with every face of length 5 through 9. Mark any subset of vertices;
each is replaced by a triangle with distinct original attachments.

**General reduction.** In avoidance of 8,16,32, a nonagon carries
only zero, one, two or three marks; the nominal eight- and nine-mark
states are impossible.

**Completed scoped extension.** If every nonagon has only pentagonal
or hexagonal neighbors, the marked graph has a simple cycle of length
8, 16 or 32. This allows arbitrarily many nonagons, heptagons,
octagons, and marks, and arbitrary adjacencies not incident with a
nonagon. With a nonagon present, avoidance would first force absence
of all marks, then lead to a contradiction by discharging. This is
not the arbitrary 5–9 theorem.

## Exact face palette and elimination of N8/N9

A simple length-d core cycle meeting m marks lifts to any length in
[d+m,d+2m], by independently choosing one or two edges through each
replacing triangle. A union of adjacent face disks has simple boundary
of length d+e−2 with marks i+j−t, where t counts marked endpoints of
the unique shared edge. This gives the full exact table in
palette.py and REPLAY.log. Write P,H,B,O,N for facial degrees 5–9,
with subscripts for marks. The standalone face test admits
N0,N1,N2,N3,N8,N9. A fully marked N9 has no permissible contact.

For N8 the eight marked vertices are consecutive around the nonagon,
so it has seven consecutive doubly marked edges. A double edge must
meet H3, B2 or O2. At the common marked corner of two successive
double edges the respective neighboring faces share an edge with
a marked endpoint. Within this set only the O2–O2 pair allows one.
Thus all seven doubly marked edges meet O2. The neighbors are
distinct by polyhedrality. All two marks of each O2 are precisely the
ends of its shared N8 edge. Consecutive neighbors share exactly one
mark, and any contact between nonconsecutive neighbors is unmarked.

Each pair of those neighbors at distance two on the seven-seat run
must be adjacent. Without the endpoint chord, their three consecutive
O2 faces together with N8 make a disk: glue the first on one shared
edge, then each successive one on the two consecutive edges meeting
at its actual cubic corner with the center and previous neighbor.
There are no other intersections (a shared vertex of two cubic face
sectors forces a shared edge). The simple boundary has length
9+3·8−10=23 and mark count 8+6−3·2−2=6, lifting 32.
The mark subtraction counts all shared edge endpoints; an interior
triple corner is subtracted three times, exactly removing its
three incidences. Within each parity of the seven seats, all
adjacencies are ordinary. An induced three-O2 path there makes
a length-20 disk with six marks, lifting32. Hence each connected
parity graph (connected by the distance-two edges) is complete:
a noncomplete connected graph has an induced three-vertex path
by taking a shortest route between nonneighbors. The two parity
cliques have four and three vertices. With the center the induced
dual graph on eight vertices has at least 7 spokes, 6 run edges,
6 even and 3 odd clique edges, for 22 > 3·8−3, the simple
projective-plane graph bound. This contradiction removes N8.

## Mark reduction under the isolated-N hypothesis

Hereafter every N touches only P/H. In particular it has no
adjacency to a B, O or another N.

* P4/P5 contacts lie in B4,O3,N2,N3. An N cannot meet any of
  those choices at a consecutive seat around that pentagon;
  hence there are no N seats on its link. P4 needs a double edge
  but its contacts with B4/O3 are only mixed. The previous exact
  P5 wheel with B4/O3 neighbors eliminates P5. Its finite check
  uses only the selected patch.
* H3 can have a double edge only to N3 (N8 has gone). At either
  endpoint of that edge another marked contact of H3 must go to
  P1,B4,O3,N2,N3, none of which can meet N3 under the hypothesis.
  Thus no double edges on H3, so its three marks alternate.
  Its mixed neighbor seats are those same types. An N2 or N3
  seat would need to touch the next such seat, impossible
  (neither sees P1). The existing H3 wheel elimination therefore
  applies.
* B2 has no N neighbor. Its mixed-neighbor reductions use only
  its own face palette and the shared seat W across an ordinary
  B2 edge (so W is not N either). Those previous local B2
  reductions and exact selected patches apply unchanged. Their
  contractible collar arguments use only the ambient degree
  lower bound five, still valid.

For these earlier local checks use
`Peter-EG-RP2-Max8-Unrestricted-Palette.tar.gz` SHA256
`61b43cebc17ec3aa65024a3ed86fc870eadbb8cd2a38120e70654875742f5112`
and `Peter-EG-RP2-Max8-No-B2.tar.gz` SHA256
`2b686c595cd7912fe70fd79b7a5be207170eba9f89127a6391c66ec9931655bd`.

Every N then has all its neighbors in {P0,P1,H0,H4}, as it only
meets P/H. Low P0/P1/H0 cannot meet H4, so the cyclic neighbor
ring of N is uniformly low or uniformly H4: consecutive seats
share a primal corner and hence meet. The table gives only H4
for N2/N3. Color every N high or low by its ring; no N bridges
the two classes. This preserves low/high separation among the
complement faces in the established max-8 octagon reduction.
Here the relevant J is again the graph on octagons touching a
low nonoctagonal face; since N meets no O, not a single octagonal
link or octagonal rim can see an N. Thus the previously verified
max-8 local elimination of actual facial triples of J, and the
no-facial J transition elimination, apply without changing their
selected graphs, low-flank palettes or mark constraints. All
sphere-cover and separator arguments used by those checks
require only minimum dual degree five on unselected faces.
Coloring N by its ring makes the old final connectivity
argument valid: the octagon proof gives J empty, and then all
octagons are high-only, separated along with all high faces
from P0/P1/H0/B0 and the low N. Euler guarantees pentagons.
Connectedness rules out the entire high set, including O, H4,
B3/B4, N2/N3 and any high N0/N1.

The complete octagon arguments are the local part of
`Peter-EG-RP2-All-Partial-Truncations-5678.tar.gz`, SHA256
`4dcd7ff35e15e1e662249035cc40e5fadcc3161a60e5d1a06a6095b319461f1f`,
and the separately linked no-facial/localization prerequisites
there. This transfer invokes their elimination of J, not their
terminal max-7 conclusion.

The residual palette is P0/P1/H0/B0/N0/N1. For low N1, the two
edges at its sole mark meet two distinct adjacent P1 faces, its
only P1 neighbors (N1–P1 is mixed only). The immediate flank
outside either P1 seat cannot be H0; the corresponding known
facial N1/P1/H0 triangle gives d=14,m=1 and lifts16. Thus both
flanks are P0. The other seven ring seats form a P0/H0 path;
a consecutive P0/H0 pair also gives the actual facial disk
with d=14,m=1. The entire path is then P0 (its end is P0),
contradicting independence of P0. Thus N1 is absent.

A nonagon N0 cannot have a P0 neighbor c. Each H0 neighbor
must then meet c (otherwise P0–N0–H0 induced disk d16
unmarked), and each P1 neighbor must meet c (P0–N0–P1
d15,m1). If p of the nine N0 neighbors are P0, c has at least
1+9−p neighbors, so its degree five forces p≥5. But independent
P0 can occupy at most four positions in a cyclic nine-link.
Hence the N0 ring contains only H0/P1, and consecutive H0/P1
would give a facial disk d=14,m=1. Every N0 therefore has
all nine neighbors H0 or all nine P1.

## Exact triple-P1 exclusion

Any mark now lies on an actual facial triple of P1. Use the
previous exact full ring-of-three-P1 proof in
`Peter-EG-RP2-All-Partial-Truncations-567.tar.gz`, SHA256
`02481e0e0e328acf933f54822dc689b5f8a9d97b40e527c5f9d0ff6037f5d7fd`.
Its local graph uses the central triple and all its immediate
outer neighbor seats, so any N0 among the selected outer
vertices touches some central P1. By the above dichotomy it
has all nine neighbors P1; hence every selected adjacency
to N0 must be P1. The stated recipe for all labels is enlarged
only by this new degree-nine unmarked option with that constraint.
The check continues to use certified facial gluing for disk
patches, and the same contractible-small boundary width
bounds for unicyclic Möbius patches. Those bounds require
only ambient degree at least five, not maximum seven.
The saturated separator prune continues to use graph edge
count and vertex degree deficiencies, independent of max
face size. External groups of selected P1 marks are counted
as before, with missing incidences conservatively allowed.

The extended exact generator reproduces 625 induced skeletons,
628,583 face assignments, 172,703 mark partitions, and the
**same eight K6 survivors**, none containing N. The preceding
proof's K6 completion argument is purely local: the three
central vertices of the facial triangle have no unused
degree, and its complementary three-vertex triangle is not
a facet, so there is no possible refinement for the deficient
outer vertices nor a second triple mark. It remains valid
in the full max-nine map. Therefore all marks are absent.

## Unmarked nonagons and heptagons

Since P1 is absent, each N0 sees only H0. For every H neighbor
of N, no P can meet that H: otherwise P–H–N would be an
induced three-face path (N sees no P), giving unmarked d16.
Call such H sterile. N does not meet B or another N.
Let b,n denote counts of B,N. Euler gives P=6+b+3n.
An adjacent P pair gives 8, and at most two P can meet
a B by the unmarked B center/three-P star of length16.

We use the unmarked heptagon-component argument in
`Peter-EG-RP2-All-Heptagons.tar.gz`, SHA256
`2ebc7bc2e7dbfd5995922994f1a393fc34a712cdeec0d2544985479341d306d3`.
Its “Saturation of a large heptagon component” section needs
no change except replacing the lower positive pentagon
count: there is no P–N or B–N incidence, adjacent B have
the same H neighbors by the induced BBH length16 path, the
heptagon P cap is unchanged, and the saturated skeleton
with two B per triangular face permits interior at their
B corners only P (the common H are included, N cannot
touch B, and every B neighbor belongs to the component).
Thus each B component has ≤4 B and ≥3 common H or is
K4 with exactly two common H.

The heptagon separator argument needs one new case,
because a smaller separator might surround a nonagon.
We verify that **no nonfacial contractible triangle through
B exists** as follows. The all-small (degrees 5/6)
and (7,6,6) collar exclusions of FOUNDATION.md and
TWO-HEPTAGONS.md in the pinned heptagon packet still work:
they use just the separator degrees and ambient degree
≥5, with no maximum-degree assumption. If any B-containing
contractible nonfacial triangle remains, choose one
inclusion-minimal among their actual triangular disks.
Its boundary does not contain N (B–N absent), and it has
at most one H (since BHH excluded). Write S for its
actual disk attachment width. The two collars have
widths ≥6 by the planar interior bound.

If S=6, the interior induced graph of that disk is a
maximal plane triangulation (3r−6 interior edges for r
interior vertices). Its triangular outer face C′ is
nonfacial in the full triangulation and strictly inside
the original boundary, as in the old proof. There are
more than three interior vertices: at r=3 their total
full degrees would be 2·3+6=12<15. All six attachment
edges go to vertices of C′. C′ cannot be all-small or
contain B, by the small-degree exclusion or minimality,
so it is [N,H,H] since N meets only H. The N of C′ can
be adjacent to at most one boundary vertex of the original
triangle (it only meets H, and there is at most one
of those there); it has at least one such adjacency since
each outer vertex of the interior triangulation is on its
outer face and is in an exterior triangular facet whose
third vertex is on the original boundary. Hence its
cross-degree is one. Each of the other C′ boundary
vertices has at most three crossed attachments since the
outer boundary has only three vertices, and their two
cross-degrees sum to five, so are two and three. At
the H with cross-degree two, the two attachment-side
arc counts on opposite sides of C′ each equal two
(degree6 minus the two C′ edges, then subtract the other
side's two). The collar facing the original boundary
has width six, so its complementary four-edge arc,
the opposite two-edge arc, and the two aligned rungs
form a simple 8-cycle by the prior collar construction.
This contradicts avoidance. Formally, the six attachments
on that outer side are exactly those to the original
boundary: any edge from C′ to a vertex outside the
original disk would cross its boundary. The arc/rung
counts on both sides project to distinct primal collar
vertices as proved in the pinned foundation.

Thus S≥7. Type (7,6,5) has both widths six and is excluded,
so at least two boundary vertices of our minimal disk
are B. The old “No contractible separating triangle”
argument now applies with the same hypotheses. To make
its use of minimality explicit, with three B boundary
vertices a common interior H would give three smaller
triangles each containing two B, hence must be facial
in all three, making degree three. With two boundary
B, a common interior H must be the single facial
third of their edge, since a smaller separator through
that edge contains both B. Every attaching internal B
shares the boundary B's H set, which is then of size
zero (three B boundary) or ≤2 (two B boundary). The
first impossible, the second forces K4, whose two
interior B would both have to be the unique facial
third of the boundary B edge by minimality. No N
attaches to a boundary B. The old P/H attachment
bounds and the checked (7,7,5)/(7,7,6) collar exclusions
apply unchanged, contradiction. Thus no contractible
nonfacial triangle touches B.

An isolated B now has the exact old P-free and sterile-H
neighbor conclusion: its link contains only P/H and its
nonfacial chords give essential triangles; these are
precisely the hypotheses of the old isolated-heptagon
Möbius patch and subsequent propagation. No external
degree-nine face is used in that selected local check.
Every P-active H has no N adjacency by sterility. A
contractible nonfacial triangle through it would
either contain B, impossible as just shown, or consist
of 5/6 vertices, already impossible. Thus every nonfacial
triangle through an active H is essential.

If there are nontrivial B components, the “Component
localization and hexagon defects” section of the pinned
all-heptagons proof applies. Choose an essential BBH
triangle from one component; each other nontrivial B
component has an essential BBH that meets it. All
these B components, their shared H counts, and near
bounds (with the chosen triangle of type BBH) are
unchanged. Ignore sterile H touching N or isolated B
when summing defects and counting active H. A far active
clean H has no N/B neighbors, its link chordless by
the preceding separation result, and has the same
alternating 3P/3H seats as in the prior proof. Its
three supports each see two P (an extra P neighbor
would give the induced P–H–H–P disk of length16), hence
cannot be N-sterile, and each supports at most one
far active clean H since there is only one seat flanked
by its two P. Thus the old upper incidence bound
21−3t+12k applies unchanged for k nontrivial B components
on t B vertices. In particular its numerical inputs are
at most 11−t near H, at most 4(k−1) far active H touching
nontrivial B, and distinct supports from every remaining
far active H. The matching lower bound is stronger:
5P−2t = 30+5b+15n−2t ≥ 30+3t+15n. Since t≥2k,
these bounds contradict.

If all B are isolated (including b=0), P have no B or
N contacts and H touching either are sterile. Every
P-active H has no B/N neighbor. Choose an essential
triangle C if present. Its closed neighborhood contains
at most twelve vertices: at most one vertex of C can
be B/N (these large vertices are pairwise nonadjacent),
the other two degrees are ≤6, the large degree ≤9,
and the six triangular edge-side incidences supply six
duplicates among external neighbors by the old near-count
lemma. With no essential triangle take the near set empty.
Every far P-active H has chordless link and hence three
P alternating with its H neighbors. Their supports are all
distinct and of defect one, as above. Summing defect over
active H only gives 5P≤3·12=36. If n>0 then P≥9,
contradiction. If n=0 the established max-8 arbitrary
mark theorem applies directly. This concludes the scoped
extension.

## Remaining frontier and replay

The difficult general cases have a nonagon contact to a
heptagon, octagon or other nonagon. N2/N3 can then connect
marked high faces and permit doubled contacts invalidating
the max-8 wheel reductions; N0/N1 may bridge color classes.
Within the exact palette, P4 needs N3 on every doubly
marked edge (three consecutive ones), and after excluding
N8 any H3 or B2 double edge also needs N3. These are
useful local flags, not global exclusions.

Run `bash check.sh` for the full palette arithmetic and
the exact extended triple-P1 reduction. The geometric
arguments and transfer audits are written, not Lean-certified.
