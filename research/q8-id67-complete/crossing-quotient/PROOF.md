# ID67 W16/B12 5/7 focal-c9: complete crossing quotient

Only this one marker, under the existing E41 mixed and all-axes >=9
constraints. Rooted generation and the separate (3,2,2) exclusion are
inherited from prior archives
6129b28115c10d85e537eef34f2adfca0852379fd6da5899de469aa8d75e8eaf and
74904d523bcd851c3dc3a40ac1e99eb70481702fc9a8d3ea9e9dbecf175fbc88.
This is not a facet decode or a complete marker exclusion.

Marker 67 has ordered lower labels {0,3,5}, upper {9}, with three odd
projected directions. Test all projected Q7 axis permutations which
preserve t and all even translations to a point of the lower set
(the image of 0 determines the translation). Test literal preservation
of both ordered sets separately. These exhaust the ordered,
parity-preserving stabilizer, and there are 36 maps. They extend to Q8
without exchanging the two facets, and preserve shift type, boundary
parity, crossing direction and the coface relation. No other
marker is identified with this one.

The 36 marked boundary masks fall into seven orbits. The caps are
16,240 representative and 84,408 expanded raw after excluding
signature (3,2,2); the latter weights each representative by its
boundary orbit cardinality. Every rooted signature, joining edge,
chosen leaf set, and residual perfect matching is transported
bijectively, so weighing by the orbit is exact for the counts.
For every stem compare its literal residual matching permutations
with the prior rooted matching routine. Check that actual edge
sets are distinct, have nine edges and the exact odd boundary.
All 120 representative-boundary actual crossings have prescribed
direction parity. Recompute D, the XOR of the two facet masks,
by independently scanning 672 squares per crossing (80,640 square
incidences). The replay checks the exact crossing orbit partition
under each boundary stabilizer.

Of the 672 expanded crossings, 96 violate the projected direction
multiplicity bound and 552 violate the coface incidence cap
(|D| must be even and at most 32). The only surviving boundary
representative is 12 (orbit size six). Its four literal crossings
partition into two orbits of sizes one and three. Each is u=1 and
passes the earlier axis-profile necessary tests. They lift to
24 eligible crossing systems. The exact two lists are in pilot.log.
No decoder or terminal search was run.
