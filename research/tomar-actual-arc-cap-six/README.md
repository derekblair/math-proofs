# At most six subplanes in an actual order-12 arc core

The companion bounds imply at most seven subplanes if a 40-point Steiner 2-(40,4,1) core satisfies Tomar's global bound of no line in three subplanes and the necessary single-line orthogonality condition relative to each subplane. Here we exclude seven too. The bound is conditional on the same order-12 hypothesis and does not decide plane existence. It is not a bound on all abstract designs, where eight is achievable without the orthogonality condition.

We use the same incidence facts as the companion packets. A point has depth equal to the number of the seven selected subplanes containing it, and its *membership label* is that subset of the seven plane names. A depth at least three label cannot repeat. Every four-point ambient line has depth sum seven plus three times the number of selected subplanes containing it. The matched lines in any selected subplane are the six distinct intersections with the others; a point of depth r lies on 5−r unmatched lines within that subplane.

## Complete local profile filtering

Take any seven unmatched lines of PG(2,3), then record the depth of its points and depth multiset of each matched line. The exact finite classifier weights.py examines all 1,716 choices. There are four types:

| Type | Point counts at depths 1 through 5 | Multiplicity | Matched line depth multisets, with repetition |
| --- | --- | ---: | --- |
| W | (0,5,6,1,1) | 468 | (2,2,4,5) once, (2,3,3,5) three times, (3,3,3,4) twice |
| X | (0,6,3,4,0) | 234 | (2,3,4,4) six times |
| Y | (1,3,6,3,0) | 936 | (2,3,4,4) three times, (3,3,3,4) three times |
| Z | (2,0,9,2,0) | 78 | (3,3,3,4) six times |

As in the earlier proof, the number of depth-r memberships is divisible by r, every matched depth multiset occurs an even number of times across members, and a local type cannot demand more distinct points of a depth than the global count. Lines through two zero points have remaining weights (2,5) or (3,4). No such line can contain three zeros. For the (3,4) type a depth-four point determines its depth-three partner, by complementary membership labels, and hence can occur in at most one such line. For the (2,5) type each line uses one depth-two/depth-five pair, never repeated. Thus C(n₀,2) ≤ n₄ + n₂n₅. The exact classifier checks these inequalities and no W member remains. In particular it rejects seven X members: their five zero points would need ten distinct depth-four points but there are only seven.

Let G on seven plane labels consist of the (2,3,4,4) matched lines. X, Y, Z members have degrees 6, 3, 0. An X and a Z cannot coexist; also no degree-three Y can coexist with fewer than four non-isolated members. The exact classifier leaves only X³Y⁴ (global depth vector (4,4,15,11,6,0)) and Y⁶Z (global depth vector (3,8,9,15,5,0)).

## Exhaustive membership charts

Each edge of G gives exactly one depth-two label with those two members; a matched line not in G contains none. Of the depth-four vertices, each G edge is contained in exactly two labels and every other pair in exactly one. Their triples must all be disjoint and different from every depth-three label. In either depth profile, n₃ + 4n₄ = C(7,3). Thus the depth-three labels are precisely the triples that are not contained in a depth-four label. The singletons and zeros are determined directly by the depth profiles (the Z member has two points with its singleton label).

- X³Y⁴: each X member is universal in G and the Y members have only those X neighbors. The complete chart search yields exactly six labelled choices for the six depth-four atoms, in one orbit under the 144 allowed permutations of plane labels.
- Y⁶Z: Z is isolated in G. The graph on the other six labels is cubic. Its complement there is a simple 2-regular graph, either C6 or two C3. Thus the two possibilities for G are the triangular prism and K3,3. The K3,3 form admits no membership chart; the prism gives exactly one labelled chart.

charts.py enumerates all possibilities with a residual required pair-multiplicity table and the set of already used triples. For a pair still needing one or two depth-four labels, it branches on every compatible 1- or 2-subset of candidate labels and subtracts its incidences. The complete search has 35/17/15 nodes for X³Y⁴/K3,3/prism and checks the symmetry using all 7! plane permutations. It therefore produces all charts, not just found examples.

## Exact ambient tests

The ambient line predicate, pair exact cover, auxiliary resolution gate, and global cap gate are identical to the companion bound-seven packet. We test only the full 13 single-line resolutions of one fixed selected subplane, and reject any missing resolution. A candidate passing those tests is still rejected if three distinct closed subplanes contain a line. We do not impose simultaneous pairwise auxiliary compatibility.

For X³Y⁴, xy-independent.py independently enumerates 1,568 normalized ambient covers. It is safe to normalize one zero-pair line as in the companion C8 engine: there are four zero points, six depth-four points, and no depth five. The six zero-pair lines use all six depth-four points, each having a unique complementary depth-three partner; a permutation of the four zeros puts the line of the chosen first depth-four point through zero pair {0,1}. Four covers pass all individual resolutions, and all four violate the global cap. For a separate structural cross-check, xy-implies8.py verifies directly a point/plane bijection to the eight-member C8 chart with its first plane forgotten: all 91,390 possible point quadruples agree on admissibility, and the raw allowed lists each have 296 lines. Thus any X³Y⁴ ambient extends to the already excluded eight-member case as well.

For the prism, ambient.py uses all ambient covers with no symmetry filter: 47,161 search nodes, 2,880 covers. Exactly twelve pass all thirteen support tests and all violate the cap. A second pruning run ambient-zeros.py exploits only the three interchangeable zero points. Each pair of zeros has a unique associated depth-four point, and these three depth-four points are distinct, as before. The permutations of the three zero points induce all permutations of their three pairs, so the three unique depth-four IDs can be ordered increasingly along the three zero-pair lines. This reduces the cover count by exactly six: 8,285 nodes, 480 covers, exactly two pass all thirteen tests, but both violate the cap.

No chart survives both necessary gates. This gives at most six subplanes in a 40-point arc of a hypothetical projective plane of order 12 containing an order-three subplane. The imported geometric inputs are from T. S. Tomar, [*Subplanes of order 3 and maximal arcs in projective planes of order 12*, v1](https://hexagonmath.org/2611.00389v1), Corollary 3.2 and Theorem A. No claim is made that the full universal census is formalized in Lean, or of absolute bibliographic priority.

## Replay

Use Python 3.10+ and only the standard library:

```sh
sha256sum -c SHA256SUMS
python3 weights.py
python3 charts.py
python3 xy-independent.py
python3 xy-implies8.py
python3 ambient.py Y-prism
python3 ambient-zeros.py Y-prism
```
