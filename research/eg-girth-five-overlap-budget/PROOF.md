# Two hexagons cannot improperly overlap without C3, C4 or C8

Assume two actual simple hexagon rings in a subcubic graph do not reuse an
unordered wedge. At every common vertex their two incident ring edges have
exactly one edge in common, so common edges form a matching and the common
vertices are exactly its endpoints.

Up to one common edge means the intersection is proper. If exactly two
edges are common, removing both from both rings gives four positive paths
among the four endpoints. Their interiors are disjoint; the two paths of
each ring have total length four. If the two resulting endpoint matchings
coincide, the paths give two simple cycles totalling eight edges, one of
length at most four. Otherwise the union of the two distinct endpoint
matchings is a single four-edge cycle on the four endpoints. Restoring
the four internally disjoint paths gives an actual simple 8-cycle.
If all three common edges are present, the six vertices induce a cubic
union; its eighteen wedges and fifteen unordered endpoint pairs force C4.

An independent literal reconstruction uses only normalized old-or-fresh
labels with actual vertex simplicity, no repeated wedge, and maximum union
degree three. Across 117,649 codes there are 745 valid rows, 672 with
improper intersection. First cycles found in the target order 3,4,8 have
counts 360,276,36. This written proof is stronger than the girth-six gate:
with graph girth at least five, absence of C8 implies proper hex overlaps.
It does not on its own bound the density of hexagons among pentagons.
