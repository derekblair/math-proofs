# Sharp packing bounds for square-rich coordinate four-faces in Q8

Let `S` be a set of coordinate squares of Q8, and call a coordinate
four-face rich if it contains at least 16 members of `S`. Richness does
not depend on the retained-edge pattern of any square. These bounds
are strictly stronger than using only the maximum pair intersection.

| Number of squares at most | Maximum number of rich faces |
| --- | --- |
| 31 | 3 |
| 33 | 4 |
| 35 through 37 | 5 |

The last line is sharp already at 35, and the middle line already at
32. The assertions are about arbitrary square sets; the examples are
not asserted to be even-square sets of 683-edge graphs.

## Intersections of coordinate faces

Call faces adjacent if their intersection is a coordinate three-face.
They then share six squares. Other distinct faces share at most
one square, since they are disjoint or intersect in dimension at
most two. A useful structural fact is that any three pairwise
adjacent faces determine one of two configurations, and every face
adjacent to all three lies in the same configuration:

* **Star:** coordinate four-faces that contain one specified
  coordinate three-face. There are five such four-faces in Q8.
* **Top:** all coordinate four-faces within one specified coordinate
  five-face. There are two opposite facets for each of the five
  possible omitted axes. Facets with distinct omitted axes are
  adjacent; opposite facets are not.

To prove the fact, take two adjacent direction sets `A=T+a,B=T+b`
with intersection `T` of size three. A third four-set adjacent
in the direction sense to both either is `T+c`, or contains
two elements of T and both a,b. In the first case a fourth
neighbor of all three must contain T, since otherwise it must
contain two T elements and all a,b,c. In the second case the three
sets lie in the same five-set U and intersect in two directions.
A neighbor of their three direction sets cannot use a coordinate
outside U: its remaining three coordinates would have to lie in
their two-direction intersection. For positions in the cube,
the star neighbors agree on the fixed bits of their shared
three-face. Every coordinate outside T is fixed by at least two
of the three faces, so any fourth compatible through the three
faces has the same fixed bits. For tops the corresponding common
bits are the bits outside U. These determine the claimed common
five-face. The analytic argument is corroborated by enumerating
all 53,760 actual triangles in the Q8 adjacency graph.

It follows that any clique with at least three members lies in
one of these uniquely determined configurations, and every face
adjacent to at least three members of the clique is in that same
star or top. The assertion does not make the entire top a clique:
the two facets for the same omitted coordinate are opposite.

## From pair counts to the sharp thresholds

Choose any k rich faces and 16 squares from each. If s=|S|, their
pairwise intersection sizes sum to at least

    ((16k)^2 / s - 16k)/2,

by Cauchy–Schwarz applied to chosen-square multiplicities. Each
nonadjacent pair reduces the trivial upper 6 binom(k,2) by at
least five.

* With k=4,s≤31, or k=5,s≤33, even one nonadjacent pair violates
  these upper and lower bounds. Thus all k faces are in a single
  star or top and have distinct extra/omitted axes. In a star they
  share a common three-face and each needs at least ten other
  squares; the resulting lower bound on s is at least 6+10k
  (more precisely, if c≤6 of the common squares are chosen, the
  union needs at least c + k(16−c)). So they must lie in a top.
  For four facets of different omitted axes, there are precisely
  four squares that are in three chosen facets and 24 in exactly
  two: there is one square in each of the four triple
  intersections; each pair has six squares including two of
  those triples. No square is in four facets. With s≤31 the
  total sum of incidences is then at most 4·3+24·2+3=63<64.
  For five chosen facets with distinct axes there are ten triple
  squares, one per triple. Every other square is in at most two
  chosen facets, so if s≤33 there are at most 2s+10≤76<80
  incidences. This proves the first two rows.

* With k=6 and s≤37 there are at most two nonadjacent pairs by
  the same Cauchy bound. Deleting one endpoint of each nonedge
  leaves a four-clique. If both remaining vertices have three
  or more neighbors in that clique they lie in the common star
  or top. Otherwise both nonedges go from one vertex to the
  clique; the other extends it to a five-clique, and the first has
  at least three neighbors in this enlarged clique, so also
  belongs to that common star or top. A star cannot contain
  six distinct four-faces. For a top there are either one doubled
  omitted-axis choice and four singles, or two doubled choices
  and two singles, since each double creates one nonadjacent pair
  and we have six members. A square belongs to at most three
  chosen faces: for each of the three coordinates it fixes in the
  ambient five-face, it belongs to at most one facet fixing that
  coordinate. To have all three memberships, those three
  coordinates cannot include an absent axis, and their bit values
  are arbitrary only on doubled axes. Thus the total possible
  number of triple-membership squares is at most
  6·2+4=16 in the one-double case (orientations exclude or
  include the doubled axis), or 2·2+2·4=12 in the two-double case
  (one free axis must be the absent one). Therefore the total
  incidences on s≤37 squares are at most 2s+16≤90<96. This
  proves the third row. For s≤35 the same proof applies.

## Sharp fixtures and exact replay

Take zero facets for three, four or five different omitted axes
of one five-face. For the first two families select every square
of membership at least two, then five or one single-membership
squares per facet respectively. This yields exactly 31 or 32
distinct squares and 16 in each selected facet. For five facets
select all ten triple squares and all 30 double squares except
one double square on each edge of a cycle through the five facets.
Then precisely 35 squares remain, with 16 in each of the five faces.
They certify sharpness at the stated thresholds and remain
fixtures when further arbitrary squares are added.

Run `python replay.py` for literal geometry and all sharp fixtures.
In the 683-edge application, choosing the even squares as S
turns the result into an upper bound on the number of sufficiently
defect-rich four-faces. The argument by itself neither improves an
edge bound nor excludes all 683-edge candidates. No Lean claim.
