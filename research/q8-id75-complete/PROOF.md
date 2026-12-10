# ID75 fully excluded at crossing geometry

Scope is the mixed E41 W16/B12 5/7 focal-c9 marker 75 given all
axes >=9, the previously verified rooted crossing coverage, and
the separate (3,2,2) exclusion (archive SHA256 dependencies
6129b28115c10d85e537eef34f2adfca0852379fd6da5899de469aa8d75e8eaf
and 74904d523bcd851c3dc3a40ac1e99eb70481702fc9a8d3ea9e9dbecf175fbc88).
No other marker or Q8 slice is claimed. The static sizing is
previously frozen in global roster archive
79c68fee37d11be2fe1bd7db0933f3cdf8a7302a59a666917b598b5b01e2a49f.

Marker75 has ordered projected L={0,3,5}, H={24}, and prescribed
vector t with three odd axes. Its even-translation stabilizer
fixing each facet is computed by enumerating the permutations
of the seven projected directions preserving t and testing
translations sending 0 into L: exact separate L and H set
preservation leaves eight maps. These extend to full cube
isometries fixing the focal direction and ordered facets, hence
preserve all required marking, boundary and crossing properties.
The ten boundary masks split into five orbits of size two.
The five static representative caps are 876,1304,2478,1392,2250,
exactly 8,300; they lift to 16,600. The transport acts on root
degrees, joins, disjoint leaf selections and residual permutations.

For every stem compare literal permutations with the rooted
matcher and check each actual crossing has nine distinct edges
and the prescribed odd boundary. For all 69 representative
crossings, check exact direction parity and D via independent
literal scanning of all 672 projected squares (46,368 checks).
Their boundary-stabilizer crossing orbits are computed and
checked for exact coverage and filter invariance. Sixty-eight
crossings fail |D|<=32, lifting to 136 of 138 crossings. The sole
other representative (boundary index 2) fails the elementary
necessary axis bound: at u=(32−|D|)/2 overlaps, with b_i crossing
plus D incidence count, each i needs max(0,(9−b_i)/2) overlaps;
available are at most u uses per axis and 2u over all axes.
This excludes the last two expanded crossings.

No eligible crossing is left. No facet decoder or terminal
solver was invoked. This is not an unrestricted Q8 upper bound.
