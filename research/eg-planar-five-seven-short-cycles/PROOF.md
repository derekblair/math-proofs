# An 8- or 16-cycle in planar cubic maps with face sizes five through seven

**Theorem.** Every finite simple connected cubic graph with a
polyhedral cellular embedding on the sphere and facial lengths
in {5,6,7} contains a simple cycle of length 8 or 16. A simple
octagonal face would itself settle the conclusion, so this also
covers facial lengths in {5,6,7,8}. The proof does not assume an
order bound, a bound on how many heptagons occur, or any separation
between them.

The [cubically planar Erdős–Gyárfás theorem](https://doi.org/10.37236/3252)
already guarantees one of the lengths 4, 8, 16, 32, 64, and 128
under its 3-connectivity hypothesis. The point here is the short
conclusion {8,16} for the face-restricted class, not the first
proof of a power-of-two cycle in planar cubic graphs.

## Reduction to isolated heptagons

Assume neither cycle length occurs. The geometric dual is a simple
simplicial sphere triangulation. Write P,H,B for its degree-5,
degree-6 and degree-7 vertices and b=|B|. Euler gives |P|=12+b.
The disk-patch rules from the
[projective foundation](https://github.com/derekblair/math-proofs/blob/9b7cfb8ad9feb061eb639e61848a9c1fdeb5dc19/research/eg-projective-large-face-excess/PROOF.md)
remain valid on the sphere. In particular:

- P is independent (two pentagons sharing an edge give 8).
- A B vertex has at most two P neighbors (a three-P induced star
  with center B gives 16).
- Adjacent B vertices have identical H-neighbor sets (otherwise
  an induced B-B-H path gives 16).

Fix a connected component of the graph induced by B, of order m.
Its number h of common H-neighbors is positive. Otherwise every
P vertex touching that component has every neighbor in it:
propagate around the P vertex's cyclic link, where a seat
consecutive to a B neighbor cannot be H (the B-component has
no H neighbors) or P (independence). Thus the component plus
those P vertices is the entire connected dual, contradicting
5(12+b) P-B edges and the upper bound 2b.

If h=1, every B in the component must have at least four B
neighbors. The skeleton on the component and its one common H
has at least 2m+m=3m edges on m+1 vertices, beyond the planar
bound 3(m+1)−6. If h=2, each B has at least three B neighbors;
the analogous skeleton has at least ceil(3m/2)+2m edges on m+2
vertices, again beyond the planar bound 3m. Thus h≥3. There
cannot be three B in the component, as these and any three
common H would give a planar K_{3,3}. Consequently every
component is isolated or a single edge.

## No separating dual triangle

A nonfacial dual triangle on the sphere separates two triangular
disks. If any exists, take an inclusion-minimal such disk (allow
either side of every such triangle). Each collar has length at
least six by the planar edge count in the foundation. The disk
chosen minimally has length at least seven: length six saturates
the interior-only planar graph, giving a smaller interior
nonfacial triangle by its outer triangle; the three-interior-
vertex case has degree sum twelve and is impossible.

An all-small boundary (maximal degree six) gives 8 by the
6/6 collar argument. Boundary (7,6,6) gives 8 by the
[mixed collar argument](https://github.com/derekblair/math-proofs/blob/01804cce717638565d203e3e04997c71f0ba05d7/research/eg-projective-two-heptagons/PROOF.md),
which only uses triangular disks and min degree five. The
(7,6,5) boundary has two collars of length six, ruled out by
minimality. Two P vertices cannot lie on the triangle. Thus the
boundary has two B, which form an entire heptagon component (it
cannot have three B). Any H in the disk adjoining one of the two
boundary B adjoins both, so is their unique facial third vertex
on that side by minimality. No interior B touches either boundary
B. There is therefore at most one H in either boundary B link
path in this disk; independence of P bounds each of those paths
by three seats.

The [exact (7,7,5) and (7,7,6) collar checks](https://github.com/derekblair/math-proofs/blob/64d767c4c70d647a49400a5ba1e7536e40732aae/research/eg-projective-excess-three/PROOF.md)
now give two arcs of total length six between the two rungs at
some boundary vertex. The result is an 8-cycle. Their assumptions
are exactly the two seat limits just proved, positive counts with
at most one 1 on each side, the respective collar lengths at least
seven and six, and the at-most-three-seat bound on a length-six
collar. The at-most-one condition follows because two 1-seats
would force all three boundary edges to have the same facial
third vertex on that side, an interior vertex of degree three.
This contradiction eliminates the separating triangles.

An adjacent B pair has at least four common H (at most two P and
one B neighbor each). The edge can have at most two facial thirds,
so at least one of its B-B-H triangles is nonfacial, contrary to
the preceding conclusion. All B are now isolated.

## Final support contradiction

Each B has a chordless seven-cycle link with at most two P seats.
If there is a P seat, the four positions at distance at least two
along the link include at most one more P. Hence some consecutive
H pair in those positions and the chosen isolated P give a facial
triangle plus leaf with center B, of boundary length 16. Thus no B
has a P neighbor. All seven of each B's H neighbors have no P
neighbor either: if a P touches one, avoidance of the same patch
forces it to see both consecutive H around that B, propagating
around seven seats beyond degree five.

Call a hexagon clean when it has no B neighbor. Every clean H has
three H neighbors and three P neighbors alternating: any four H
seats in its chordless six-link yield the four-hexagon 16-patch,
and P are independent. Each of those H neighbors has exactly two
P neighbors, the facial thirds along its edge to the clean H; a
third P would give an induced P-H-H-P path and a 16-cycle. It
cannot be clean, since every clean H has three P. But an H that
touches B has no P at all by propagation, another contradiction.
There is a clean H because each P (of which there are 12+b)
must have H neighbors and none of them can touch B.

This is a written topological application of exact previously
checked finite local lemmas, not a Lean proof of the embedding
or a priority claim.
