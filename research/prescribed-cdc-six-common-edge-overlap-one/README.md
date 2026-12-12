# One overlap-one endpoint against a disjoint small endpoint

For a six-mark robust no-flow object with a common edge, suppose the
first endpoint's two exterior supports have sizes (3,4) and share
exactly one label, and the other endpoint has disjoint exterior
supports of sizes (2,4) or (3,3). All four are proper, and each
endpoint's exterior supports together contain every mark. Opposite
the common edge neither vertex has another incident common edge,
so the common intersection is just this one edge. We exclude
this restricted case. The general overlap/overlap and larger-core
cases are not part of this theorem.

Label the root supports of the first endpoint by masks 7 and 57
with labels 0 through 5; the shared mark is 0, the other two
labels of the 3-arm and the other three labels of the 4-arm can
be permuted arbitrarily. For a disjoint (2,4) second endpoint,
classify its selected 2-set by whether it contains 0 and by the
number of other labels it takes from the 3-arm. This gives five
representatives, masks 24,10,6,9,3. For a (3,3) second endpoint
select the 3-set containing 0, giving the three representatives
25,11,7. Its complement is the other exterior arm.

The companion disjoint-small kit regenerates exact labelled
rooted color profile catalogs for supports of sizes two, three
and four from the earlier exact four-mark certificate. All
actual profiles in an obstruction are represented up to
their conservative paired cut bounds: a pure pair period would
already solve the whole object by merging the two labels and
using the certified unconstrained-relative five-mark theorem.

Normalize the common stem to 1. Choose exterior stems 2 and 3
and rotate each child normalized palette accordingly. Evaluate
every product of points of both child profiles, adding colors
by XOR coordinatewise, including at the shared mark. Also
include the global swap of 2 and 3. This is the full physical
profile for the first endpoint, with the sixth coordinate
forced by conservation. The other endpoint is compiled by
the disjoint version of the same rule. Clip cut costs at four,
using the verified paired min-plus fork formula.

Group every endpoint state by its six paired singleton cut
IDs. A pair of groups can be discarded if at any singleton
cut the upper cap still cannot reach four in both orientations.
Grouping changes neither the remaining literal color profiles
nor the exact paired singleton gate. Across the eight role
orbits there are 75,916,827,966 raw pairs, counted by product
of group sizes. The gate leaves 2,742,681,905 literal color
comparisons, every one with a nonempty intersection. The
Python independent implementation uses full physical labels
and scalar XOR rather than the packed compiler and checks
518 literal overlapping endpoint profiles and all their cut
IDs. No possible failure is found even before the non-singleton
cut tests.

Run the source-only `replay.sh` against adjacent prior
four-mark certificate shards or supply their exact joined file.
The finite search is exact C++ with a direct Python control,
not an end-to-end Lean theorem.
