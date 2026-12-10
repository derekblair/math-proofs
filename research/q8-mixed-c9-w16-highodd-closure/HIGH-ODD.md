# All 38 high-odd, weight-16, boundary-14 nine-crossing slots excluded
 
For a hypothetical square-free 683-edge subgraph of Q8 with exactly 41
even squares and mixed odd-degree weights (8,16), consider a focal axis
of nine defect crossings. When the corresponding projected shift has
weight 16 and projected odd boundary has size 14, there cannot be five
or more odd projected direction multiplicities. This uses the [previous
seven-crossing exclusion](https://github.com/derekblair/math-proofs/blob/933c17569dcce7354338892c07431be88f8c369f/research/q8-mixed-c7-closure/CLOSURE.md),
which puts all axes in the at-least-nine regime.
 
The replay reconstructs the 38 normalized slots from the frozen 92-row
marker list and checks that four disjoint tranches cover them exactly.
It examines 15,313 marked boundaries and 202 literal crossing geometries.
Exact prefilters exclude 198, and the other four have zero affine facet
pairs. All results are geometric; none requires a cardinality relaxation.
 
The source archive SHA-256 is
58c1c9c8f285476666dfd9a4cd1e35d431955b2d5b4e173fb1e2d3a277937d80.
Extract and run sh replay.sh in c9-w16-highodd-union. The archive includes
all source, raw logs, exact roster audit, and 240 independent multiplicity
checks plus 200 direct coface checks. PROOF.md and BASE-METHOD.md inside
state the completeness conditions and the facet-label symmetry.
 
This does not exclude boundary size 12, weight-16 boundary-14 projections
with fewer than five odd directions, other projected weights, or the
full 682-versus-683 problem. No Lean or priority claim.
