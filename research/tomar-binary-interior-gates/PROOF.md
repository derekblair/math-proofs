# Four-subplane matched-line tests as a binary constraint problem

In either four-subplane profile, fix an exterior (the ambient lines lying in none of the four selected planes). This leaves 72 independent internal choices in each plane for the pencil case and 48 in each plane for the triangle case. The shared lines are already determined. The twelve oriented orthogonal-resolution tests on the six shared lines become only six binary constraints on these four internal choices. This follows from an incidence identity and is not restricted to the projective-space controls.

## Exact dependence on just two choices

Let the four selected subplanes be P,Q,R,S. Consider the auxiliary orthogonal-resolution test at the four-point shared line L=P∩Q, from the viewpoint of P. Its nine contact colors are the points of P off L. An ambient line not contained in P has one point in P, and its other three points form the relevant tangent triple when that point is off L.

Changing any line contained in P cannot affect a tangent triple. Any line in Q not contained in P meets the line L at a point of Q. Since this point lies in P and its P-contact is unique, that contact belongs to L and is excluded from the test. Thus the test depends only on the fixed exterior, the fixed shared lines and the two internal choices in R,S. The same holds when viewing L from Q. Both requirements therefore make a single binary relation on R,S. Repeating for all six shared lines gives a complete graph of binary relations on the four internal-choice variables, one relation for every complementary pair.

A related necessary count helps prune individual transversal rows. Relative to P and matched line L=P∩Q, the exterior points of either R or S number nine. Six of the nine off-L contacts do not lie in that other plane, and their chosen tangents each supply exactly one point of that plane. The other three contacts lie in it. Their chosen tangent supplies either zero or three of its exterior points, according to whether it lies inside that plane. Thus any valid transversal contains exactly one tangent contained in R and exactly one contained in S. In the pencil profile these are different tangents, since the contact of R∩S with P is the common point on L. In the triangle profile they may be the same tangent, the shared line R∩S. This count is an optional early test for the search, not a substitute for checking partition of all triples.

## Exact control on the two projective-space exteriors

The control reconstructs all 40 points and 130 lines of PG(3,3). For the pencil it chooses the four planes with normals (0,1,0,0), (0,0,1,0), (0,0,0,1), (0,1,1,1). For the triangle it chooses the four coordinate planes. It freezes lines lying in none of the four and the six forced shared lines. It generates all internal choices directly as the ordered orthogonal Latin squares or the binary affine array with an arbitrary singleton permutation. Every original projective interior occurs in the generated list.

For a matched line and a choice of its two relevant interiors, enumerate all possible disjoint transversal classes, one triple per off-line color. Test exact cover of the 81 tangent blocks. These are full single-line resolution tests, not merely the presence of one parallel class. Repeat in both orientations and assemble the six binary relations. Join the six relations on the four variables.

| Fixed projective exterior | Choices per plane | Allowed pairs for each of the six relations | Four-way survivors |
|---|---:|---:|---:|
| Pencil | 72 | 3 | 1 |
| Triangle | 48 | 2 | 1 |

The unique four-way survivor in each is the original PG(3,3) interior. Thus altering only the selected-plane internal lines cannot turn either of those particular exteriors into a different candidate passing the matched-line tests. The original PG(3,3) has four subplanes on every line of the ambient core, so the global cap already excludes it from the actual plane. Other exteriors are untested here.

The exact standalone replay is `node verify.js`. It enumerates both oriented relations directly without invoking projective symmetries. The proof lets a search reuse each relation rather than repeatedly checking it while changing the two irrelevant interiors. The results do not exclude either profile or change the conditional cap four.

[Previous four-profile characterization in PR #165](https://github.com/derekblair/math-proofs/pull/165). [Tomar’s transverse and orthogonal classes](https://hexagonmath.org/pdf/2611.00389v1).
