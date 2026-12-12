# Support 28: the two degree-ten exceptions are excluded

Assume the order-62 K4-free maximum-degree-12, no-free-13 branch,
with a selected minimal triangle-Ramsey F-core of support 28.
Here its two exceptional F-degrees are both ten, with all other
active F-degrees eight. Let P consist of ordinary vertices high
(F-codegree four) to both exceptions, and p=|P|. This excludes the entire (10,10) exceptional-degree profile at surplus
four, but not the other support-28 profiles or Erdős #151.

The [support-28 local anchor bounds](../erdos151-order62-support28-surplus-bound/PROOF.md)
give the ambient codegree-four cap and the seven ordinary charts.
Both degrees have been rechecked at the correct support-28 parameters.
The [common bridge argument](../erdos151-support28-surplus-two/PROOF.md)
for adjacency of the two exceptions and p≤2 transfers regardless
of their degrees, as the [earlier degree-ten case](../erdos151-support29-ten-ten-overlap/PROOF.md)
spells out. That earlier case's exclusion for p≥6 uses only the
two degree-ten counts, the bridge facts, and the absence of three
twin slots in those seven ordinary charts (checked here).
Its [p=4 adjacent-anchor theorem](../erdos151-support29-two-degree-ten-closed/p4/PROOF.md)
uses the degree-ten sides, inherited ambient books and the R47
protected active-vertex argument, none depending on support 29.
All of these parts consequently transfer to support 28.

## Direct pentagon normalization for p=5

For p=5 the prior written incidence proof (ibid.) gives exactly
five common neighbors, all in P, and F[P] is a pentagon. Every
unique-side chart slot has exactly two nonadjacent P neighbors,
and each of the five independent pairs of P occurs once per side.
Fix a cyclic order on P. Label each exclusive side vertex by its
pair, making the other known edges deterministic. Two such labels
can be adjacent in the exceptional chart only if their pairs are
disjoint, by triangle-freeness of that chart. The allowed
disjointness graph is a 5-cycle, so each side has exactly 32
possible labeled chart patterns (the subsets of its edges).
Every actual pattern is therefore tried, without requiring the
earlier support-29 atlas.

Our support-28 degree-ten atlas has 567 unsigned input rows;
all 32 explicit patterns match an input chart by literal graph
isomorphism (not just a color signature). For each unordered pair
of patterns, form the fixed alignment on P, test the observed
ordinary chart positions, and apply the bridge/low-count
constraints. This retains 272 choices before quotienting.
Canonical rotation and reflection of the pentagon preserves
both side graphs and all codegrees; it gives 54 geometries.
The [prior exact cross-matrix/endpoint algorithm](../erdos151-support29-ten-ten-overlap/PROOF.md#2-canonical-pentagon-lookup)
then yields only one q=2 case (one cross pattern), and one q=10
case (124 patterns), where q counts ordinary vertices high to
exactly one exception. These are the same remaining categories
as at support 29, although the total geometry count increased.

For q=2 the surviving cross pattern forces r=4, saturating
the allowable nonexceptional remaining high count. Enumerating
the ten unknown cross bits and the compatible role assignments
gives 1,024 and 15,750 cases respectively, with zero passing
the local ordinary completion checks. For q=10 the
[written terminal](../erdos151-support29-ten-ten-overlap/PROOF.md#4-written-terminal-for-q10)
uses only the fixed pentagon, seven ordinary charts, and the
matching between its opposite sides, and rules out an ordinary
vertex seeing all ten high-bearing exclusive vertices. The
written argument does not depend on the size of the deleted
ambient support. Thus p=5 is impossible too. The remaining
untested case is p=3; no Lean verification.

Run `bash replay.sh` to rebuild the two input atlases and check
the exact normalization and terminal. It uses the atlas source
from the sibling support-28 surplus-two packet; supply
`PRIOR_DIR` if moved.
