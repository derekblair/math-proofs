# Completed literal crossing layer for marker 55 (not facet/terminal closure)

The preceding packet (archive SHA256
3772b3c9e9aa9807bb7b857fb1b989de40608c985e7bb58d17e184dfe96f9d4c)
establishes an exact 144-map stabilizer, all nine boundary orbits,
and the disjoint closure of five cheap orbits totaling 11,592 expanded
raw matching permutations. It cites the rooted-coverage bounds and
the separate prior (3,2,2) exclusion. This supplement executes exactly
the four previously uncovered representatives, not any other marker.
Their respective raw caps 1,224+1,344+2,032+2,892=7,492. Weighting
by their boundary orbit sizes gives 66,864 expanded raw, and together
with the previous 11,592 accounts for all 78,456 marker-55 raw
matching permutations after the prior signature exclusion.

Each exact raw residual permutation and rooted-generator matching was
compared; all actual crossing graphs were checked for duplicates,
nine distinct edges and the exact odd boundary. All projected
axis parities agree with the ordered marker. The boundary stabilizer
further partitions actual crossing graphs into disjoint orbits;
the replay verifies every image is in the literal roster, category
is preserved, and orbit size times boundary orbit size gives the
expanded count. This lifts soundly because the projection automorphisms
fix the ordered facet marking and preserve t, as proved previously.

Every potential crossing graph was independently checked against
each of the 672 squares of Q7 to compute D, the XOR of its facet
even-square sets. This agrees with the edge/cached coface operator.
All 24 representative-boundary crossing graphs meet coface weight
and parity constraints. Independent elementary axis arithmetic then
excludes 9: if b_i is the crossing count on axis i plus D-incidences
on that axis, at least max(0,(9-b_i)/2) overlap squares are needed
on axis i, whereas there are exactly u=(32-|D|)/2 overlap squares,
each contributing one incidence to each of two distinct axes.
The 15 other actual crossing graphs also pass the earlier count-only
axis filters; this does not assert a feasible facet cocycle.

Rep 4 and rep 0 have zero actual crossing graphs. Rep 10 (boundary
orbit size 18) has 6 graphs, all eligible, split into 4 further
orbits with u1,u1,u2,u2. Rep 40 (boundary orbit size 4) has 18 graphs,
9 rejected in two orbits, 9 eligible in two further orbits with u2
(size 6) and u4 (size 3). The total live representative list is
therefore exactly six: two u1, three u2 and one u4. They lift to
72+60+12=144 eligible crossing systems. The 36 expanded rejected
systems all fail axis counts. All six exact representative crossing
systems are printed verbatim in pilot.log.

No affine facet decoder or terminal/cardinality search is run by this
packet. A surviving crossing, even with the correct overlap and all
checked axis filters, is neither a completed facet state nor evidence
for 683. The unrestricted Q8 upper bound is not addressed.
