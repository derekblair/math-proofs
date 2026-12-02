# Shared degree-nine witnesses and the augmented ten-parent reciprocal group

## Scope and pinned input

This is a local narrowing, not an exclusion of the whole profile or proof for order 62. Work in the support-29 surplus-six profile `(9,9,10,10,8^25)` from draft #179. Let A,B be the degree-nine exceptional vertices, C,D the degree-ten exceptions, and call degree-eight vertices ordinary. All graphs, adjacencies, links, and triangle counts below concern the edge-minimal triangle-Ramsey core F, not its ambient graph G. Use the four degree-nine and nineteen degree-ten link rows of the [pinned local sieve](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-local-sieve/PROOF.md) at excess A=6. The ordinary link control from that same sieve implies that high slots are independent and that an ordinary center with two high slots has exactly two common neighbors of those slots, both low slots. Low, mid, and high mean codegree 2, 3, and 4 in F. A slot in the link of x stands for a neighbor y, and its degree in that link equals the codegree of xy.

The numerical code independently applies the gates to the frozen 112-word published roster supplied and recomputed from commit prefix `2c7840e`. The numeric scope is precisely the roster bytes in `roster.csv`; it does not layer or assume any later unpublished replay. Exceptional typed words use edge order AB, AC, AD, BC, BD, CD and digits 0 absent, 1 low, 2 mid, 3 high. There is no end-to-end Lean claim.

## Degree-nine shared-witness gate

For each degree-nine atlas row, and each slot of given degree, take the sorted degrees of its neighboring slots. The exact signatures are

| Edge codegree | Sorted f9 witness-codegree signature |
|---:|:---|
| 2 | 33, 44 |
| 3 | 234, 333, 334, 344, 444 |
| 4 | 2233, 2333, 3333 |

Thus at a low AB edge its two common witnesses always have identical ordered pairs of codegrees to (A,B): each endpoint separately has either both middle or both high. This covers the complementary cases (3,3), (3,4), and (4,3), not only (4,4). In particular if AB is low and one common witness has both links high, both actual common witnesses have both links high. A common witness joined high to both endpoints of the positive AB edge cannot be ordinary or degree nine: it has two adjacent high slots, excluded by both atlases. Therefore they are exactly C,D. Those two common witnesses are nonadjacent by K4-freeness, giving the only possible typed word `133330` whenever AB is low with any shared high witness. This alone eliminates `103030`, with no hypothesis about ordinary reciprocals.

For AB mid/high the same two-sided signature test applies, without falsely assuming a third common witness is high: mark every C,D which is incident to both A and B with its ordered pair of actual statuses. All remaining witnesses are ordinary and their codegree pair cannot be (4,4). Test whether a list of these pairs of total length codegree(AB) has both listed signatures. This is a necessary test; it does not claim other retained pairs are realizable. In particular any low occurrence of an endpoint-side mid-edge signature requires exactly one accompanying mid and one high witness on that side, not a second low. An overlap of the two high witness sets is confined to C,D.

## Augmented common-high geometry

Let P be the set of ordinary centers with both C,D high. Let S be P plus whichever of A,B have both C,D high. This is a subset of the high slots of both actual f10 links. If S is nonempty then CD is absent since the two high slots at every member of S are independent. For u in P, every neighbor in S is a common neighbor of the high slots C,D in the ordinary link; there are exactly two such common slots in the whole link and each is low. Thus every ordinary row of F[S] has degree at most two, and each edge from P to S is low. In particular F[P] is exactly the ordinary reciprocal graph: its endpoints each send their common low toward one another, and no ordinary reciprocal can have another exceptional witness pair because both common witnesses have adjacent high slots. This last argument does not assume anything about how an exceptionally centered vertex sends its own bridges.

Now take u in S of degree nine. Every adjacent ordinary P-member uses one of the common-low slots of its two high slots C,D, by symmetry of edge codegree. The six unordered pairs of high slots across the four f9 atlas rows have at most two common-low slots; when two, the entire common-neighbor set of those two high slots consists of these two low slots. Therefore if u already has two ordinary neighbors in S, it cannot have an additional degree-nine neighbor there (any such neighbor would be a third common slot). Otherwise the at most one other exceptional neighbor in S raises the degree by at most one. Consequently F[S] has maximum degree two, even when the optional edge AB is mid or high (the latter may already be ruled out separately). No step identifies arbitrary common neighbors with high common neighbors.

The literal nineteen f10 rows admit exactly 18 shapes as induced degree-at-most-two subsets of their high slots. A component is a path or a cycle of length at least four and recorded as (order,edges); the sorted component list is exact up to isomorphism. The only size-six shape is C4 plus two isolated vertices and no larger shape occurs. The only five-edge shape is C5; each four-edge shape contains C4. By including the two possible marked f9 vertices in S and literally deleting their marked positions, `control.js` lists all necessary induced ordinary shapes. The four clip rows contain 18/14/10/8 distinct ordinary shapes for 0 marks / 1 mark / 2 nonadjacent marks / 2 adjacent marks, respectively. In particular both f9 doubly high implies no d=3 or d=5, and d=4 can occur only with P exactly C4 and A,B isolated in S. If AB is present, d≤2. Here d counts ordinary reciprocal edges, not all low edges of the augmented shape.

There is a second, untyped cycle test independent of S. If an ordinary reciprocal cycle C4 or C5 is present, each of its vertices has used both common slots on cycle neighbors, so a common neighbor of C,D outside the cycle cannot touch any cycle vertex. The complete f10 atlas has 27 labelled high C4 subsets and 33 labelled high C5 subsets (counting within atlas rows, not quotienting submasks by automorphism). For C4 the atlas slots missing the entire cycle have size zero or two and form an independent set; for C5 there are none. Hence a reciprocal C5 forces the full common neighborhood N(C)∩N(D) to equal that five-cycle, irrespective of edge codegrees of proposed extra common vertices. A reciprocal C4 is incompatible with any adjacent pair of common neighbors outside the cycle, irrespective of their statuses. In particular either extra common f9 vertex (even both links mid/low) rules out reciprocal C5, and an adjacent pair of such extras rules out reciprocal C4.

## Both ten-valent links all-high

Only under the additional assumption that both f10 vertices have all ten incident F-edges high does the full common neighborhood J=N(C)∩N(D) equal S by definition. Then every ordinary member of J has degree exactly two in F[J], using its two common-low slots. Every degree-nine member also has degree at least two because every pair of high slots in the f9 atlas has at least two common slots, hence has degree exactly two by the augmented bound. Nonempty F[J] is thus a single C4 or C5 (two triangle-free cycles require at least eight vertices, but the augmented atlas gives at most six). In `133330` or `233330`, A,B are adjacent vertices of J, so P must be P2 or P3, respectively as J is C4 or C5; in `033330` they are nonadjacent, so P is two isolated vertices or an edge plus an isolated vertex. This is an exact structural classification conditional on both f10 charts being all-high; no unconditional elimination of these three typed words is claimed.

## Exact published-roster overlap

Relative to the old 18 ordinary shapes when CD is absent and the empty shape when CD is present, the new independent gates fully exclude four of the frozen 112 words:

`103030, 103033, 103130, 103230`.

They restrict compatible ordinary shapes in 43 other words and leave 65 unchanged relative to that baseline. The 43 counts in the log are abstract local-allowance counts, not losses measured against any unpublished search or evidence that individual allowed shapes are globally realizable. In particular `033330` is clipped from 18 to 10 shapes and `133330,233330` each from 18 to 8. Applied to all 4096 labelled typed words, the AB signature test alone rejects 1508 (656 low AB, 264 mid AB, 588 high AB). The archive checker traverses complete literal atlas submasks, with a second include/exclude traversal for the base eighteen shapes, and enumerates all remaining common-witness statuses independently of the global search.

Replay with Node and Bash:

```sh
set -euo pipefail
sha256sum -c SOURCE.sha256
node control.js roster.csv | diff -u REPLAY.log -
```
