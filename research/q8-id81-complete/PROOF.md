# ID81 completely excluded at the exact crossing layer

This result concerns only the mixed E41 W16/B12 5/7 focal-c9
marker 81, under the existing all-axis >=9 assumption. Rooted
coverage and the earlier (3,2,2) exclusion are dependencies,
respectively archives
6129b28115c10d85e537eef34f2adfca0852379fd6da5899de469aa8d75e8eaf and
74904d523bcd851c3dc3a40ac1e99eb70481702fc9a8d3ea9e9dbecf175fbc88.

The ordered projected marks are L={0,3,5}, H={57}; direction parity
has one odd axis. The exact stabilizer enumerates every permutation
of the seven projected axes preserving t, and every even translation
that can send 0 into L, keeping separately those preserving L and H.
There are 36 such maps. Each fixes the focal axis and ordered facet
convention, and preserves all crossing geometry and coface counts.
No equivalence to another marker is assumed. The 24 marked
boundary masks partition into five orbits; raw cost 8,060 across
representatives lifts to 41,160. This lifting transports each
root placement, chosen joins and distinct leaves, and each
residual matching permutation. The executable comparison of
literal permutations to the rooted perfect matcher checks every
representative residual matching.

Exactly 52 actual crossings occur on the five boundary
representatives, yielding 240 after multiplying by orbit size.
Every crossing has nine distinct edges, its specified odd
boundary and the exact direction parity. Each D is checked
against independent per-square coface incidence (34,944 tests).
51 actual crossings violate the necessary coface cap (the D
weight must be even and at most 32), lifting to 234. The one
remaining crossing (boundary index 0) violates the elementary
overlap degree budget: with u=(32−|D|)/2 and
b_i the crossing plus D incidence count on axis i, the profile
needs max(0,(9−b_i)/2) overlap incidences at i, at most u there
and at most 2u total. It represents the last six expanded
crossings. The replay checks each literal geometry orbit,
its disposition, and the weighted totals.

No crossing is eligible. Thus the marker is excluded without
any facet decoder or terminal model. This does not settle
other markers or the unrestricted Q8 upper bound.
