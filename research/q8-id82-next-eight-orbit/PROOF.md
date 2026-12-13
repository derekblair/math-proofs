# Eight next literal stems of marker 82: three terminal exclusions by symmetry

This supplement uses the already-audited exact ID82 complete one-state terminal
proof (archive SHA256 9c7d895fdeaffda040a2fe4f2ea8f8941c4a12ed795f752ad284dd041d2fe753)
and unique overlap-four facet decoder (SHA256
29c879fea5aae1187b8e835bfa3d036adb20d585264c69fcf3f89ca2839b988f).
The geometry enumerator, boundaries and zero-based (boundary, root placement,
stem) labels are unchanged from tranche 2 (SHA256
10967f1ec1486766a9ec161c1295929887656e234d7a3ec4885b319936bca0e3).
One may replay those inputs independently; this supplement does not duplicate
their bounded terminal solver.

The checkpoint is (0,3,13). Among 732 retained stems (after previously
excluding signature (3,2,2)), this is stem 31, with raw cumulative 50
including its sole perfect matching. The next eight consecutive stems
(0,3,14) through (0,3,21) each have one raw permutation, so exactly eight
literal tests. The new checker compares each literal matching with the
unchanged rooted adjacency generator. Only 14,17,19 have a matching.
Each has the prescribed odd boundary/direction parities, D size 24 and overlap
four, and passes the count-only prefilter. The remaining suffix is 1,058 raw
permutations. No inference is made about those slots solely from this run.

## Why every facet state above each of these crossings is excluded at 683

The literal marker line is `0 3 5 121 7 4 0 3 5 121 0`. A permutation of
coordinate bits 3,4,5 fixes all four marked points and the focal coordinate 7
pointwise, and in particular fixes the exact ordered facet labels: its cube
automorphism does not exchange the facets or their parities. It preserves
the odd-lift parity right side, crossing cofaces, and cube consistency
conditions when the crossing graph, both facet sets, and the coordinate
labels are jointly transported. Thus even without fixing a gauge it gives a
bijection of all legal full parity states above the source crossing state
and all those above the target crossing state. Each such map also preserves
retained edge count and square-freeness of an actual graph. The earlier
exact decoder showed precisely one legal parity state above the source
crossing graph at the required u=4; the subsequent terminal proof showed
that it cannot be realized by a square-free 683-edge graph. Consequently
any graph above an image crossing graph would pull back to the excluded
source parity state, impossible. This relies on neither using the same
repair normalization nor rerunning a terminal model in transformed coordinates.
The six distinct images in this orbit all satisfy the same exclusion;
only three new images are counted in the tested slice and no placement is
claimed for the other two images in the unsearched suffix.

The independently literal supplement checks all 1,792 square incidences
for the transformed unique source parity state and the two directions of
the crossing-to-odd-state implication. It is supplemental, not a claim
for arbitrary ID82 crossings, a whole mixed branch, or the Q8 maximum.
