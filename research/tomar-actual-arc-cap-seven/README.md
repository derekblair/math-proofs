# At most seven subplanes in an order-12 arc core

This is a finite exhaustive sharpening of the companion sharp abstract bound of eight in a Steiner 2-(40,4,1) design. The abstract sharp-eight construction remains valid. This packet uses an additional **necessary** condition from an actual order-12 plane: relative to every order-three subplane, each of its thirteen lines must have an orthogonal auxiliary resolution in Tomar's sense. The proof needs that condition only on the thirteen lines of one fixed selected subplane. It does not assume pairwise auxiliary compatibility and does not solve whether a projective plane of order 12 exists.

We import Tomar's conclusion that each line of the 40-point maximal arc is in at most two subplanes, and the companion abstract proof that the total number is at most eight. We show that eight is impossible if the orthogonality condition also holds.

## General incidence setup

Let eight family members be indexed by plane labels 0 to 7. A point's membership label is the subset of these planes that contain it; its *depth* is the size of that label. Points of depth at least three have distinct labels: otherwise their joining line would lie in at least three selected planes. Two selected planes meet in one line, and all these 28 matched lines are distinct. An ambient line meets each subplane in one or four points; its depth sum is eight plus three times the number of selected planes containing it. A point of depth r has 5−r unmatched lines in each selected plane through it.

The 13-point planes are PG(2,3). To see why the local enumeration covers every possibility without a further classification, delete one line from a 13-point plane. The remaining lines give an STS(9), and the four deleted points index its four parallel classes. The companion exact STS(9) census gives the unique affine system and its unique resolution, so adding those four infinity points reconstructs PG(2,3).

Each selected plane has six unmatched lines. Exhaustively evaluating every six-line subset of PG(2,3), by normalized ternary homogeneous coordinates in weights.py, yields the four local types below. Besides point multiplicities, the program retains the matched line depth multiset for each type and checks that it is determined by the type.

| Type | Points at depths 1,2,3,4,5 | Number of six-line subsets |
| --- | --- | ---: |
| A | (1,1,6,5,0) | 468 |
| B | (0,3,6,3,1) | 936 |
| C | (0,4,3,6,0) | 234 |
| D | (0,2,9,0,2) | 78 |

Every weighted membership count at depth r is divisible by r. Also matched line occurrences of each depth multiset pair up, since a matched line belongs to exactly two selected planes. These tests leave only shape counts (A,B,C,D) equal to (0,0,8,0), (2,2,0,4), (4,0,4,0), (8,0,0,0). The second has only four depth-four points globally, but a type-A plane needs five. Thus the remaining cases are C^8, A^4 C^4, A^8.

## Membership chart normal forms

In all three cases, let G be the graph on plane labels whose edge is a matched line of depths (2,4,4,4). Its other matched lines have depths (3,3,4,4). Each edge in G gives exactly the unique depth-two point with that edge as its membership label. The complement graph F has exactly two depth-three labels covering each edge. A depth-three label is a triangle of F; repeating a label is impossible.

### C^8

Every G-degree is four, so F is cubic. Every F edge has two common neighbors, because it lies in two distinct depth-three triangles, and those exhaust the other two neighbors of its endpoints. Thus across every F edge the closed neighborhoods are equal, forcing F to be two K4 components. All eight triples within those components are the depth-three labels. Each depth-four label has two members in each component, since it cannot contain a depth-three label as a subset. Each pair in one K4 appears with precisely two pairs in the other K4 (the corresponding line has two depth-four points), and those pairs must be disjoint, or the two four-labels would share a triple. Therefore the graph between the six pairs on each side consists of three K2,2 components, matching the three partitions into complementary pair-pairs. Every permutation of the three matchings of a K4 is induced by a relabelling of its vertices, giving the unique chart used by c8.py. The total point depth vector is (4,0,16,8,12,0) at depths 0 through 5.

The four depth-zero points are interchangeable in this chart. Each line through a pair of zeros also contains two depth-four points; the four labels on an external line are disjoint. Hence a fixed depth-four point can lie on only one zero-pair line, because the other depth-four point is determined by its complementary label. The six zero pairs use all twelve depth-four points. We may therefore normalize the zero pair on the first depth-four point's line to {0,1}. This is the only symmetry filter applied in c8.py.

### A^4 C^4

G has degree one on the four A-members and four on the four C-members. Each C-member needs at least one A-neighbor, using all four A degrees. Thus G is a K4 on C plus a perfect A-to-C matching. Normalize the matching A_j--C_j. For each complementary edge A_i--C_j with i different from j, its two depth-three triangles must use the other two A-members outside {i,j}; no two C-members are adjacent in F. This forces all twelve depth-three labels, and none can be an all-A triple. The eleven depth-four labels must cover all remaining 44 plane-label triples precisely once: no triple can repeat or be a size-three depth label. There are 24 admissible fours; the explicit complete exact cover finds one chart. The global depth vector is (3,4,10,12,11,0).

### A^8

G is a perfect matching, giving four unordered pairs of plane labels; every depth-three label chooses one member from each of three different pairs. The global depth vector is (2,8,4,16,10,0). Through either zero point z, its line with the other zero has two depth-four points. Its eight lines to depth-one points all have depths (0,1,3,4), using every remaining depth-four point. Its four other lines then all have depths (0,2,3,3), from the weight sum and pair uniqueness. For each depth-three point in such a line, the depth-two label must be the unique matching-pair omitted by its depth-three label. The depth-three point cannot be on both zeros' lines of this form, since the two lines would also share that depth-two point. Thus the two groups of eight depth-three points encountered on the two zero fans are disjoint and exhaust all sixteen.

Fix a matching pair j. The four depth-three labels omitting it form two complementary pairs of binary triples on the other three pairs, one complementary pair for each zero. Any two distinct binary complement-pairs in a three-cube form the four solutions of a single parity constraint on two coordinates, with the third free. For any two matching pairs, their projected binary pair choices occur exactly twice in depth-three labels, since their joining selected planes have a (3,3,4,4) line. If one of the two possible omitted-pair groups gives a parity constraint on that coordinate pair, the other must give the opposite parity constraint on the same coordinates. Hence the omitted-pair groups pair off: up to permutation and flips of coordinates, groups 0 and 1 link coordinates 2 and 3 with opposite parities, and groups 2 and 3 link coordinates 0 and 1 with opposite parities. This is exactly the chart in a8.py. The ten depth-four labels exactly cover the remaining 40 plane-label triples. The complete exact cover of the 14 admissible fours has one solution.

## Exact ambient and auxiliary checks

For each normalized labelled point set, a possible ambient line is a 4-set of points whose membership labels have union all eight plane indices and whose six pairwise intersections all equal one common set. This is necessary by the one-or-four intersection property. Conversely an exact cover of all 780 ambient point pairs by such lines gives a valid ambient S(2,4,40) with all eight prescribed subplanes: a line containing a pair of points of a prescribed plane then contains all four points there. These possible line lists and covers are generated from scratch without a cutoff. Distinct equal-label zero points are kept distinct.

For one fixed selected subplane, each of the 117 ambient tangent lines (those meeting it once) gives a triple of the 27 outside points, colored by its unique interior point. The outside triples form an STS by the unique ambient line; the nine triples colored by any one subplane point form a parallel class. For each of the thirteen omitted four-role lines, list all point-disjoint nine-tuples taking one triple from each of the other nine colors. An exact cover of the 81 retained triples by such classes is exactly the required auxiliary. A failure on any omitted line suffices to reject, regardless of whether other auxiliaries might be compatible. This condition is necessary from Tomar's Corollary 3.2(i). Its interaction with the abstract incidence restrictions is the new obstruction.

When a candidate passes all thirteen individual orthogonality tests, test the global property rather than assuming it: span a 13-point candidate from each ambient line and an off-line point, check closure under every pair join, and reject when a line is in at least three distinct such subplanes. This spans every subplane, since its own line and off-line point generate it. No compatible simultaneous auxiliary system need be searched.

| Chart | Ambient search nodes | Ambient covers | Fail some support | Pass all 13 but violate global cap | Survive both |
| --- | ---: | ---: | ---: | ---: | ---: |
| C^8 | 23,048 | 1,568 | 1,564 | 4 | 0 |
| A^4 C^4 | 6,224 | 360 | 354 | 6 | 0 |
| A^8 | 287 | 16 | 14 | 2 | 0 |

The fully independent replay in independent.py uses literal copies of the normalized label charts, directly checks every point-line depth count is one or four, reverses ambient exact-cover tie order, generates auxiliary classes from the first uncovered outside point instead of choosing a role, and detects all subplanes from the ambient noncollinear triples. It independently reproduces all three cover counts and the 4/6/2 split across surviving fixed-base auxiliary tests, none surviving the global gate.

The three cases are exhaustive; the assumed 40-point arc in an order-12 plane therefore has at most seven subplanes. This is **not** an improvement to the abstract bound for all S(2,4,40) with the global line-load condition alone: eight is attainable there.

## Replay and verification scope

Use Python 3.10 or later (only the standard library). The Python census is exact and uses no external solver. Its universal symbolic chart reductions are written above; there is no claim that this full negative computation or the imported theorem has been formalized end-to-end in Lean. The companion sharp-eight proof includes ordinary kernel checks of incidence arithmetic and the ten-cap positive control.

```sh
sha256sum -c SHA256SUMS
python3 weights.py
python3 c8.py
python3 mixed.py
python3 a8.py
python3 independent.py
```

Tomar reference: T. S. Tomar, *Subplanes of order 3 and maximal arcs in projective planes of order 12*, [v1](https://hexagonmath.org/2611.00389v1), Theorem A, Corollary 3.2 and §7. The abstract bound of eight is established in the companion source archive. No absolute priority or order-12 existence claim is made.
