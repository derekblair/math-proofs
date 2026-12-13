# Marker 25 excluded at crossing geometry

Scope: W16/B12, parity 5/7, focal c9, in the mixed E41 setting
with all axis counts >=9. Prior rooted coverage and independent
(3,2,2) exclusion archives:
6129b28115c10d85e537eef34f2adfca0852379fd6da5899de469aa8d75e8eaf,
74904d523bcd851c3dc3a40ac1e99eb70481702fc9a8d3ea9e9dbecf175fbc88.

The ordered lower anchors {0,3,12} and upper anchor {17} are
preserved separately, as is the projected direction parity vector
t. Enumerate directions permutations preserving t and translations
sending 0 into the lower set. Require the translation even, and
require exact L and H set preservation. The four resulting projected
maps extend to cube isometries preserving the focal axis and
ordered facets, so transport roots, joins, leaf assignments, and
residual matching permutations, in addition to the coface and
axis constraints. This is only a within-marker transport.

The ten marked boundary masks form six orbits. Their representatives
0,2,6,8,4,5 have caps 876,1304,1392,2250,2478,2478 respectively,
for a fixed 10,778 representative permutation cap, lifting to
16,600 after multiplying by boundary orbit sizes 2,2,2,2,1,1.
Every rooted residual matching decision is cross-checked by
literal permutation; each emitted crossing has nine distinct
edges, its exact odd boundary and the prescribed projection
direction parity. All 73 distinct representative crossings
receive independent 672-square literal D checks (49,056 incidences)
and exact disjoint boundary-stabilizer orbit coverage.

The XOR D of the two facet masks must have even size at most
32. Seventy-two representative crossings fail this coface cap,
lifting to 136 expanded crossings. The other representative
(boundary index 2) fails the elementary axis incidence necessity:
with b_i the chosen crossing plus D incidence count on axis i
and u=(32−|D|)/2, the required overlap contributions
max(0,(9−b_i)/2) must be at most u at each i and at most 2u
in total. It lifts to the final two expanded crossings. All
138 expanded crossings are therefore impossible.

No facet decoder or terminal solver was used. Equal expanded
counts to another marker are not an identification, and none was
used. This does not settle any other marker or unrestricted Q8.
