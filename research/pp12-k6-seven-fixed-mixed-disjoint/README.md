# Seven fixed matching colors: one six-cycle and one double-triangle support

In the unsigned elation semibiplane model, consider a fixed-point-free
local involution of a derived K12 one-factorization fixing exactly
seven of its eleven matching colors. Its two moved color pairs project
onto a six-cycle and two triangles on the six collapsed vertex blocks.
This packet exhausts the subclass with **0 common projected edges**
(support masks 1880 and 28707 in lexicographic edge order). Other mixed
support orbits are not rooted by this particular packet; it does not
resolve all seven-fixed symmetries or order-12 plane existence.

## Support, capacity, and exact phase census

Two colors interchanged by the involution cannot use a transposition
edge or use both physical edges between a pair of collapsed blocks:
either case would overlap their conjugate. Their projected support is
therefore a simple spanning 2-factor. On a common support edge the two
paired orbits must use different alignments. The mixed shape is always
one six-cycle and two triangles. Three vertices in one triangle form
a cut in the cycle, so the crossing count is 2, 4 or 6. Consequently
the overlap sizes are 4, 2 and 0. The direct support control expands all
ten unordered partitions of six vertices into triples under literal
dihedral cycle relabeling, and verifies one orbit per overlap size.

Invariant colors fill residual cross-edge multiplicities two minus
the number of projected supports using the edge. The six transposition
edges split into fixed colors in loop profiles (6), (4,2), or (2,2,2).
The primary adds nondecreasing loop-free matching copies one at a time
after inserting the loop colors; the alternate directly chooses each
allowed matching's multiplicity. Both agree on the entire residual
skeleton list and count map.

For each oriented cycle component, a moved color uses endpoint bit
t(v) on the edge leaving v, and the opposite bit on the incoming edge.
The alignment on u→v is t(u)+t(v)+1 mod 2, so each cycle imposes
alignment XOR equal to its length mod 2. The single six-cycle has even
XOR and its starting bit only names a moved color; the two triangle
constraints have odd XOR and retain one relative phase between their
component starts. On a common edge the second support's alignment is
the complement of the first. The three parity equations have
independent supports as binary masks: a six-cycle cannot coincide
with a disjoint union of triangles or one triangle. Fifteen bits plus
one phase, minus three independent equations and five star cut gauges,
give exactly 256 assignments before duplicate-color quotients.
The union is connected because it includes a six-cycle. Thus a cut
trivial on the moved support union is the common constant flip; a
repeated fixed matching mask is supported entirely outside that union
and independent modulo gauges.

The primary transports alignment positions and the single relative
phase abstractly under the support stabilizer. Its phase transport
recovers the source endpoint bits at preimages of both target triangle
roots and complements the bit whenever the cyclic orientation reverses.
The two support labels cannot exchange, as their shapes differ.
The alternate expands all twelve physical endpoints, permutes them,
re-extracts the matching sets and relative triangle phase, and uses
the root-2 star instead of the primary root-0 star. Their entire
stabilizer histograms agree. The extra pointwise control matches
abstract and literal relabeling at every root-0 normalized state and
each relevant action. A nonfree orbit would lift to an automorphism
beyond the common flip and is excluded by the preceding bound
|Aut|<=2. A separate literal physical edge script verifies matching
completeness, the seven fixed colors, the two support masks, and
the three loop populations. The exact census has 599 labeled fillings and 107 normalized skeletons, with 70, 1,968, and 8,116 free representatives for the three loop profiles, totaling 10,154.

## Exact rooted exclusion

The unsigned construction is described in
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf).
At each deleted column, five rainbow 2-factors partition the remaining
complete graph on eleven vertices. Compatible partitions from two
different deleted classes have overlap tables with every row and
column permuting (1,2,2,2), depending on whether their root anchors
agree. Forgetting the actual names relaxes the necessary condition.
Both circuits enumerate rainbow factors and exact covers with
independent indexing, branch rules, and opposite deletion orders.
The primary translates exact partner domains by flipping endpoints;
the alternate generates partner domains directly. Translation only
assumes local factorization invariance, not a plane extension. The primary rejects all 10,154: 24 empty domains, 10,015 exhaustive zero-pair joins, and 115 fallbacks. Fallback totals were 766 links, 4 paths, 0 triangles, and zero four-way survivors. The alternate rejects all 10,154: 10 empty domains, 10,029 exhaustive zero-pair joins, and 115 fallbacks. Fallback totals were 766 links, 4 paths, 0 triangles, and zero four-way survivors.

Run `sh replay.sh` with Python 3 and C++17. The separate geometry,
literal physical census, all-state action comparisons, and exact
rooted outputs are checked. No Lean, priority, full-f7, or plane claim.
