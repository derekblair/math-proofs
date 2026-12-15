# Marker 58: complete crossing quotient, two live orbits

Scope: W16/B12 parity 5/7 focal c9, mixed E41 and prior all-axis >=9.
Prior rooted coverage and separate signature (3,2,2) exclusion:
6129b28115c10d85e537eef34f2adfca0852379fd6da5899de469aa8d75e8eaf,
74904d523bcd851c3dc3a40ac1e99eb70481702fc9a8d3ea9e9dbecf175fbc88.

The ordered projected labels are L={0,2,3,5}, H={} and t has one
odd direction. Every even translation of a projected cube map
sending 0 into L, and every axis permutation preserving t, is
tested for exact L and H setwise preservation. The 48 resulting
maps extend by fixing the focal axis and ordered facets. Thus
they preserve boundary masks, crossing geometry, edge counts,
coface constraints and the permitted signatures. They transport
each rooted placement, exceptional join, leaf choice, and
residual matching permutation without changing its cost. No
other marker is identified with this one.

Eight marked boundaries fall into four orbits. Reps 2,4,0,1
have respectively 912,1220,1776,4200 raw permutations, fixed
total 8,108; multiplying by orbit sizes 1,4,2,1 gives 13,544.
The replay checks every rooted residual permutation against
a literal matching generator. Reps 2,0,1 have no actual crossing.
Rep 4 has 28 literal crossings, disjoint and all matching the
boundary and projection direction parity. Every such crossing
receives independent literal Q7 coface checks (18,816 square
incidences). Its complete boundary-stabilizer crossing orbits
are verified exact and disjoint. Twenty crossings fail |D|<=32
where D is the symmetric difference of the facet masks, and
lift to 80 rejections. The other eight pass count-only axis
eligibility and split into two orbits, size six with overlap
u=1, size two with u=3. These lift to 24 and 8 eligible crossing
systems, respectively. Both exact crossing inputs are reproduced
in pilot.log.

No facet decoder or terminal solver was invoked. The crossing
layer is complete, the two facet cases remain unresolved, and
there is no inference for other markers or unrestricted Q8.
