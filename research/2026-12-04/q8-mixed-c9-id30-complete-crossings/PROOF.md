# ID30 completely excluded by crossing coface count

Scope is only the W16/B12 parity-5/7 mixed E41 focal-c9 marker 30,
given the prior all-axis >=9 constraint. Exact rooted coverage
and separate signature (3,2,2) exclusion are inherited from
archives 6129b28115c10d85e537eef34f2adfca0852379fd6da5899de469aa8d75e8eaf
and 74904d523bcd851c3dc3a40ac1e99eb70481702fc9a8d3ea9e9dbecf175fbc88.

The ordered marker sets are the projected lower
anchors {0,3,12} and upper {23}, and the literal direction parity
has five odd axes. Tests of all direction permutations preserving
the vector, together with each even translation sending 0 into
the lower set, find four maps preserving both anchor sets.
These extend to cube automorphisms preserving both ordered facets
and the focal direction, hence all necessary crossing constraints.
They act on the set of eight marked boundaries, rooted placements,
joins, leaf assignments and residual matching permutations.

There are five boundary orbit representatives: 0,4,6,2,3.
Their raw caps 1008,1644,1644,1872,1872 sum to the fixed
8,040 representative cap; their orbit sizes 2,2,2,1,1 give
12,336 expanded raw matchings. Direct permutations verify every
rooted matching. Each actual crossing has nine distinct edges,
the exact odd boundary and the prescribed direction parity.
There are respectively 26,10,10,4,4 actual crossings, 54 total,
and all are checked against all 672 projected squares. The
coface set D is the XOR of lower and upper facet defect sets,
and must have even weight at most 32 because nine of the 41
defect squares are mixed. Every actual crossing violates the
coface cap, and the independent literal square scan agrees
with the cached coface method. All exact within-boundary
stabilizer orbits are checked for coverage, equal disposition,
and disjointness. This rejects all 100 expanded crossings.

No decoder, terminal model, or other marker was searched.
The matching square-incidence obstruction removes marker 30,
not any broader unrestricted Q8 case.
