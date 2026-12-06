# Opposite-corner hexagons force a short dyadic cycle

Let a finite connected simple cubic graph be cellularly embedded in a connected closed surface. Assume facial boundaries are cycles and any two distinct hexagonal faces meet in at most one vertex or one common edge. In particular these hypotheses hold in a polyhedral embedding. Write n for its order, χ for Euler characteristic, c=max(0,−χ), and f_i for the number of faces of length i. If it has no C4, C8, or C16, then

    n ≤ 56c + 32 f_3 + 24 f_4 + 16 f_5.

A 4-face itself gives C4; we keep its term to display the accounting. For ordinary girth at least six, n>56c guarantees C8 or C16. For triangle-free embeddings without C4, n>56c+16 f_5 suffices. No edge-/face-width or orientability assumption, no maximum-genus asymptotic, and no geometry is used.

## Local certificate and why it covers the actual map

A 6-face F has an opposite-corner pattern if the four faces across the two sides at one vertex and the two sides at its opposite vertex are all 6-faces. Those exterior faces are mutually distinct: if two were equal, that face and F would share two distinct edges, contrary to the pairwise intersection hypothesis. At the first vertex, the two exterior faces share the third edge incident to that cubic vertex. The three faces therefore have exactly the forced common edges and no other intersections between a pair: any other common vertex or edge would enlarge the already prescribed one-edge intersection. Their ordered boundaries can be renamed

    [0,1,4,5,6,2], [0,2,7,8,9,3], [0,3,10,11,12,1].

The opposite corner is 5. The two remaining hexagons are written [4,u1,u2,u3,u4,5] and [5,w1,w2,w3,w4,6], orienting each cycle independently; orientability plays no role. Each interior slot is either an existing vertex (outside the center face, whose pairwise intersection with the new face is exactly its designated edge) or a new vertex. Each new face is simple, so within its four slots the fresh vertices are all distinct. The second face can use any old vertices of the first new face, including formerly fresh ones. This exhausts every allowable identification, without assuming that the two new faces meet only on their prescribed opposite-corner common edge. The checks are even a relaxation: they need not prove that a surviving chart extends to a surface.

Each candidate union must be a graph of maximum degree three; a pair of face cycles intersects in at most one vertex or precisely a common edge; each edge belongs to at most two of the selected faces; a vertex never uses the same wedge (unordered two incident edges) as a corner of two faces. The wedge check is valid for cubic vertices: any pair of their three incident edges occurs in only one corner of the vertex disk. No omitted exterior edge can invalidate a simple cycle in a selected union. We test C4, C8 and C16 by exact simple-path enumeration on the union itself.

Result, independently obtained:
- 61 admissible first-flank graphs, 14 of them with no tested dyadic.
- Those 14 yield 118 admissible second-flank completions, all containing a tested dyadic.
Python labels fresh slots distinctly and verifies direct adjacency with vertex sets. The independent JavaScript branches over canonical next-fresh labels (restricted-growth order), uses integer edge/wedge encodings, and verifies cycles with adjacency bitmasks. Both test the same necessary conditions but construct and count the candidates independently.

## Global accounting

Each good hexagon in a dyadic-free map has at least two edges across to nongood faces. Indeed there are three opposite-corner patterns, each omitting one pair of opposite sides; their three omitted pairs partition the six sides. Zero or one bad side would let one pattern through. Two bad sides opposite each other would likewise let one pattern through. Consequently 2h≤Σ_bad ℓ, h the number of good faces, charging to opposite facial side incidences. The map may be nonorientable; each edge still has exactly two sides. In the cubic case good faces are all hexagons. Euler gives f=n/2+χ and total long-face excess L=Σ_{ℓ>6}(ℓ−6)=−6χ+3 f_3+2 f_4+f_5. Therefore n≤Σ_bad (ℓ+2)−2χ. For long faces use ℓ+2≤9(ℓ−6); each short face of length ℓ then contributes ℓ+2+9(6−ℓ)=56−8ℓ. This is the displayed claim.

A near-cubic version also holds. Assume minimum degree at least two and all facial walks are cycles; call a face good if it is a hexagon all of whose vertices have degree three. Require the above proper pairwise intersection only for good faces. If q counts degree-two vertices and t=Σ_{deg(v)≥4}(deg(v)−3), a dyadic-free map satisfies

    n ≤ 56c+35q+13t+32 f_3+24 f_4+16 f_5,
    2n ≤ 190c+96q+103 f_3+74 f_4+45 f_5.

There are at most 2q+4t nongood hexagons (each touches a noncubic vertex, and their degree sum is at most 2q+4t). Euler now gives 2f=n+t−q+2χ, and L=−6χ−2t+2q+3 f_3+2 f_4+f_5. Add 8(2q+4t) to the bad incidence-plus-count budget for those hexagons. This proves the first bound as above; nonnegativity of L gives 2t≤6c+2q+3 f_3+2 f_4+f_5 and hence the second. Polyhedral maps automatically have proper intersections; the version stated permits degree-two vertices if the pairwise hypothesis is only imposed on good faces.

## Primary context and replay

Heckman–Krakovski, https://doi.org/10.37236/3252, prove the planar cubic 3-connected conjecture via clusters and discharging; in particular their sections 2–3 use local short facial clusters. Their global result gives a dyadic of length at most 128, not the quantitative any-surface implication here. Culus, https://arxiv.org/abs/2610.26403, transfers the planar result to large-width projective embeddings. Alspach, https://arxiv.org/abs/2007.05133, treats the cycle spectrum of honeycomb toroidal graphs. No priority claim about using hexagon clusters or the known torus result; the stated local certificate and order inequalities have been verified here. More general cellular maps with arbitrary face intersections are not covered by this local enumeration; the earlier sparse-face geometry applied in a different scope. This is not a proof of general EG.

Run python3 verify.py and node independent.js; expected [61,14,118,0]. Run lean OppositeHex.lean under ordinary Lean 4.27 for the conditional integer implications (propext and Quot.sound only, not the complete graph argument). All scripts use only standard facilities.
