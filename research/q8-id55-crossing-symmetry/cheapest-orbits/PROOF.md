# Marker 55 (W16/B12, 5/7, focal c9): exact quotient and first five orbits

This packet uses the prior W16/B12 census, its rooted 5/7 coverage
(the ID82 packet used the same generator), and the independently sealed
signature (3,2,2) exclusion. These are named dependencies: census SHA
6a80841e51b55879a8b58471d1155443f4abfb3d67d45795b4686e9c84d00756,
rooted design SHA
6129b28115c10d85e537eef34f2adfca0852379fd6da5899de469aa8d75e8eaf,
and signature exclusion SHA
74904d523bcd851c3dc3a40ac1e99eb70481702fc9a8d3ea9e9dbecf175fbc88.
It does not close the whole marker, the whole slice, or the 683 question.

Marker 55 has ordered projected facet labels L={0,1,3,5}, H={} and
prescribed projected direction parity t with three odd axes. Enumerate
the 7! axis permutations preserving t; a translation is uniquely
determined by the image of 0, which must be in L. Test every even
translation so obtained for exact L-set preservation. These choices
exhaust parity-preserving ordered-facet cube automorphisms on the
projected labels: a cube automorphism is a translation followed by a
coordinate permutation. The 144 maps fix the focal axis and extend
with the same projected affine map to both facets. Thus they preserve
the marking and crossing constraints, including the boundary parity
split and the shift condition. This is a bijection of actual candidates,
not just an unmarked distance-profile comparison.

Exact membership testing partitions all 60 boundaries into nine
orbits. The complete static weighted matching cap is 78,456; the
sum of representative raw caps is 10,012. Each root stencil, selected
joining edge and distinct leaf assignment is transported bijectively,
as are its residual matching permutations, so these expanded counts
lift by orbit size. Equal-degree-root order and sorting output labels
are only enumeration conventions, not marked roles.

Only the five cheapest boundary representatives were executed. Their
IDs (boundary indices within marker) are 2,13,44,52,59 and orbit
sizes are 1,6,12,3,1. Each representative's only remaining signature
is (5,2) and its cap is 504, for a total of 2,520 literal residual
permutations, 11,592 by lifting. None has a valid actual crossing
system. The first checker compares direct residual permutations to
the original rooted matching implementation. A second generator
independently considers all eligible positions of the degree-five
root (on the smaller odd boundary side) and degree-two root (outside
the larger boundary parity), both choices of the joining edge,
and every legal disjoint leaf selection from the correct neighbors.
Every other active vertex has degree one, so a residual perfect
matching is exactly the missing edge set. This independent generator
has 252 leaf assignments per representative and again zero completions.

**Open** in this packet: representatives 4,0,10,40 (respectively
1,224, 1,344, 2,032, 2,892 raw), whose orbits cover 37 marked boundary
masks and 66,864 expanded raw permutations. Neither decoder nor
terminal/cardinality solver was invoked.
