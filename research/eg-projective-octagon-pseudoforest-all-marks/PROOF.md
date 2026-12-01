# Essential-cycle projective octagon pseudoforests with completely arbitrary marks

Let G be a finite simple connected cubic core with a polyhedral
cellular embedding in the real projective plane and face sizes
5, 6, 7, 8. Mark any subset of core vertices and replace each by
a triangle with distinct original attachments. Suppose that the
octagon adjacency graph is triangle-free, is a pseudoforest (each
component has at most one simple cycle), and each of its cycles
is essential in the geometric dual embedding.

**Theorem.** The resulting graph contains a simple 8-, 16-, or
32-cycle. There is no restriction on octagon–heptagon adjacency,
which pentagon or heptagon vertices are marked, the numbers of
faces, core order or edge-width. In particular all octagon forest
adjacencies are covered regardless of markings or other
adjacencies.

## Previously proved reduction

Assume for contradiction that all three target lengths are
avoided. Write P,H,B,O for faces of lengths 5,6,7,8 and indicate
their number of marks by a subscript. The entire remaining palette
is P0,P1,H0,H4,B0,B3,B4,O1,O2,O3, by the following two stages.

* [Unrestricted 5–8 palette](../eg-projective-max8-local-and-contacts/palette/PROOF.md), `Peter-EG-RP2-Max8-Unrestricted-Palette.tar.gz`, SHA256
  `61b43cebc17ec3aa65024a3ed86fc870eadbb8cd2a38120e70654875742f5112`.
  Run `python3 check.py; python3 regions.py; python3 patch.py`
  in that order to reproduce its palette and exact P5 wheel.
  Its H3 proof also invokes the earlier all-P1 local wheel.
* [Two-mark heptagon elimination](../eg-projective-max8-local-and-contacts/no-b2/PROOF.md), `Peter-EG-RP2-Max8-No-B2.tar.gz`, SHA256
  `2b686c595cd7912fe70fd79b7a5be207170eba9f89127a6391c66ec9931655bd`.
  Run `bash check.sh` to cover 72,226 patch rows and 19,818,920
  mark assignments, no survivor. `--python` duplicates its
  coloring and cycle check independently.

Define low nonoctagonal types P0,P1,H0,B0, and high
nonoctagonal types H4,B3,B4; no low–high adjacency is
permitted by the exact pair table. Individual octagon
components are monochromatic on their nonoctagonal links by
the [two-color argument](../eg-projective-max8-local-and-contacts/contacts/PROOF.md) in `Peter-EG-RP2-Marked-Octagon-Heptagon-Contacts.tar.gz`,
SHA256 `de3a2f7777a6018b095eeacf957a017a63f7c85308729408936d1810c4a8d697`
(run `python3 check.py`). We recall why that step does not
use its marking restriction. No two octagonal seats can be
consecutive around an octagon, because such consecutive
neighbors meet, creating an octagon triangle. Delete the
octagonal seats from each link. Any color change between two
remaining seats occurs exactly across a deleted seat (an O–O
edge) whose two incident triangular dual facets have third
vertices of opposite colors. Thus the transition edges are
even at every octagon. A nonempty even edge subgraph of a
pseudoforest is a union of its unique cycles. At each vertex
of one such cycle, the two link arcs between its two cycle
edges have constant opposite colors. Each edge strip carries
a color on either side, from the corresponding triangular
facet; the facet labels the same side consistently at both
ends. This gives two boundary components of the tubular
neighborhood, one of each color, so the cycle is two-sided
and hence inessential in the projective plane. That is
contrary to the hypothesis. Hence all octagonal components
are monochromatic. This uses no restriction on any contact
between an octagon and heptagon.

O3 cannot belong to a low component because it has no low
contact. For a low O2, its two marks are nonconsecutive since
none of P0,P1,H0,B0,O1,O2 permits a double-marked contact
with it. Its only possible low nonoctagonal ordinary contact
is P0. But two P0 neighbors would make an induced dual path
P0–O2–P0: P0–P0 gives an unmarked 8. The two leaves have
no extra vertex contact by cubicity, and glue along one edge
each, making a disk of core length 14 with both O2 marks on
its boundary. It lifts to 16. Thus at most one P0, so at
least three of the four ordinary edges go to octagons, and
a low O2 has octagonal degree at least three.

We prove the following remaining statement with a standalone
exact finite computation: every low O1 has octagonal degree
at least two, even allowing any number of B0 neighbors.

## Nine-face finite cover for low O1

Label the center O1 by 0 and its eight distinct cyclic
neighbors by 1,…,8, with the two P1 meeting its marked corner
in seats 1 and 2. These two neighbors must be P1: the low
alternatives and the octagon palette forbid mixed contact
with any other face in its low component, including O1/O2.
All eight center triangles (0,i,i+1), cyclically indexed,
are known actual primal corners.

We consider separately a low O1 with no octagon neighbor
and a low O1 with exactly one octagon neighbor. In the second
case that neighbor is O2 (O1–O1 is forbidden), and the shared
edge is ordinary. It cannot be adjacent to either marked P1
seat even by a chord. Indeed O2–P1 must have one marked
endpoint, the unique mark of that P1, which is the common
O1 premise. Then O1 and O2 would share an edge with that
marked endpoint by cubicity, and their unique shared edge
would not be ordinary. Thus this optional O2 seat is one of
4,…,7; seats 3 and 8 already have prescribed adjacency to
a marked P1 via the center link. Within the selected patch,
O2 can meet only P0/P1 apart from the center; no H0/B0 contact
is allowed. Any of the other positions is P0,P1,H0,B0.

Several necessary constraints prune labels and chords:

* The immediate flanks 3 and 8 cannot be B0. A flank B0
  together with O1 and the neighboring marked P1 forms
  an actual facial dual triangle. Its three primal disks
  glue to a disk of length 8+7+5−6=14 with the sole marked
  vertex on the boundary (the common corner of all three
  is unmarked, as B0 is unmarked). Thus it lifts to 16.
* Each further P0/P1 neighbor must meet **both** seats 1
  and 2. A missing contact gives a dual induced P–O1–P1
  path, whose disk boundary has length 14 with one or two
  marks. The leaves do not intersect; respectively one
  and two marks both lift to 16. In this count the extra
  pentagon's mark, if any, differs from the central mark:
  exactly three faces (0,1,2) meet it.
* Each H0 seat must meet at least one of seats 1 and 2.
  Otherwise the induced actual facial triangle 012 plus
  H0 as a leaf is a disk whose boundary has length 16
  and no marks: the central marked vertex is interior.
* The third face at the other end of the shared primal
  edge of 1,2 is distinct from 0 by polyhedrality. It is
  either a common selected ring neighbor of 1 and 2, or
  there must be an available slot outside the selected
  ring at each of 1 and 2. This is a necessary (not
  sufficient) capacity constraint. P0–P0 is forbidden by
  its unmarked core 8 witness.
* Enumerate all center and ring edges and any further
  chords not excluded by these constraints. Every label
  bounds the number of adjacencies by the face degree,
  and the nine-vertex induced simple projective skeleton
  has at most 3·9−3=24 edges. This enumerates every actual
  induced skeleton (possibly many impossible extras).

For each candidate, enumerate all possible mark incidence
groups (one group for each distinct marked core vertex on
a selected face). The compulsory central group is {0,1,2};
no selected exterior face belongs to it. Each further P1
has a single mark, so we assign it to a fresh or extant
noncentral group. A group contains at most three distinct
selected faces, pairwise adjacent by cubicity; unlisted
members may be any outside faces. If present, initialize
the two distinct marks of O2 as two groups each containing
its seat. Every P1 meeting O2 must share one of those
groups (its mixed-edge palette), and a P1 not adjacent to
O2 cannot share either. These constraints retain every
possible real mark pattern even if some relaxed patterns
are geometrically unrealizable.

## Disk dynamic program and witness

For each vertex subset S of the selected dual skeleton,
the checker certifies a disk patch if S consists of one
face or can be obtained from a certified disk by adding
one face whose common edges with it form one proper
consecutive boundary path. To check multi-edge gluing, all
consecutive edge pairs in that path are witnessed by
**known actual** center triangles (0,i,i+1). The program
constructs a graph on the shared edges, joining two only
when one of those known corner triples proves they meet at
a primal vertex. It checks this graph is a path (connected,
correct edge count, maximum degree two) and is proper on
the new face. Thus it never assumes unknown triangles are
facial. The same path is on the old disk boundary: it
consists of boundary edges along an unselected face, and
where two such edges meet at a known shared corner the
missing sector is that face. By polyhedrality and cubicity
there are no other identifications or extra shared vertices.
Gluing along this path preserves a disk with simple
boundary. It suffices that the dynamic program recognizes
some disks, not that it finds every disk.

For a recognized subset the simple boundary length is
the sum of face degrees minus twice the number of its
internal shared edges. The number of marked boundary
vertices is the number of global mark groups with one or
two selected members: three are interior, zero absent.
A mark not included in any face of the patch does not
belong to its boundary; missing group members live outside
and therefore never increase the selected cardinality.
For a core simple cycle of length d and m marks the
length interval [d+m,d+2m] is realized independently by
the one-edge and two-edge paths in each replacement
triangle connecting its distinct entrance and exit.
The exact checker finds such an interval containing
8,16 or 32 in every retained row. Runtime totals:

* Isolated O1: 3,241 labeled/corner choices, 773,862 full
  induced rows, 775,250 mark partitions, zero exceptions.
* One neighboring O2: 72 labeled/corner choices, 572 full
  induced rows, 996 mark partitions, zero exceptions.

Thus every low O1 has octagonal degree at least two.

## Conclusion and replay

A low octagonal component has minimum degree two, so its
pseudoforest hypothesis forces it to be a cycle. The
degree-three requirement for O2 and nonexistence of low O3
make this a cycle of O1, impossible because O1–O1 has no
contact. Thus all octagonal components are high. The high
faces and high octagonal components are disconnected from
the low faces; Euler gives pentagons, which are low. By
dual connectedness the high faces and the octagons cannot
exist in avoidance. The [5/6/7 arbitrary-mark theorem](../eg-projective-all-567-partial-truncations/PROOF.md)
then closes, as pinned in the immediately prior packet
(`Peter-EG-RP2-All-Partial-Truncations-567.tar.gz`,
SHA256 `02481e0e0e328acf933f54822dc689b5f8a9d97b40e527c5f9d0ff6037f5d7fd`,
`bash check.sh`).

For this packet, `bash check.sh` builds the exact C++17
checker and reproduces `REPLAY.log`. Check repository files with `sha256sum -c SOURCE.sha256`; the listed archive checksums pin the standalone upstream packets. Replay generators in a fresh copy. The proofs of
geometric coverage and the global topology are written,
not Lean-certified. This does not cover arbitrary
contractible octagon cycles or the unrestricted
Erdős–Gyárfás conjecture. No priority is claimed.
