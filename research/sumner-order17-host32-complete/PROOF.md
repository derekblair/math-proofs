# Sumner's finite order-17 embedding statement, actual host 32

For every oriented tree of order 17 and every 32-tournament there
is an injective map carrying each tree arc to a tournament arc.
The host size is optimal: a cyclic regular 31-tournament has maximum
outdegree 15 and omits the pure out-star with 16 leaves.

This is a finite mathematical and deterministic computational theorem
at order 17, not a proof of the general Sumner conjecture or an
end-to-end Lean formalization. Do not infer a host31 result for nonstars.

## Exhaustive inventory
Generate rooted trees from multisets of rooted trees of smaller order,
totaling one less than the new order; use minimum AHU word over all
root positions for each underlying free tree. The independent light
checker verifies every actual tree, its leaf count and distinct AHU
key. The multiset Euler product gives R_n as the coefficient of
x^(n-1) in product_{d<n}(1-x^d)^(-R_d). At odd order 17 the centroid
is unique and invariant. Every noncentroid vertex-rooting determines
its immediate edge toward the centroid, and conversely an edge-marked
tree roots at the endpoint farther from the centroid. Therefore the
exact free census is R_17 - sum_{i=1}^8 R_i R_{17-i}; marked edges split
into unequal rooted halves, counted once by their smaller size.
Distinct valid AHU keys matching that independent count prove
completeness without assuming someone else's inventory.

Separately the signed census is 1,166,732,814 oriented isotypes and
14,830 isotypes fixed by global reversal: 583,373,822 reversal
classes. For a rooted child-topology group of multiplicity k, take
a multiset of both signs of its oriented rooted choices. Fixing
reversal requires even k and a multiset of full reversal pairs.
For a two-vertex center with different rooted half shapes, two
central arc directions give no reversal-fixed class. Identical shapes
give an ordered source/target pair of oriented rooted types, fixed
iff those halves are mutually reversed. The proof does not rely on
this count. It also reproduces the published order16 census.

Exactly possible leaf strata are L=2..16:
- L<=6: integral weighted Dross–Havet bound floor(3(17+L)/2)-3<=31,
  including antipath/rounding justified in #249 below.
- L=7: SEVEN-LEAF-PROOF.md and anti32.js. All 1,297 balanced
  antidirected residuals pass, with the weighted proof for their complement.
- L=8,13,14,15: FOUR-STRATA-PROOF.md and exact actual-host32 replay.
- L=9,10,11,12: exact middle-strata procedure and logs. See
  SCORE-AND-HALL-PROOF.md for the general degree-filter proof and
  independent geometric Hall proof for the twelve-leaf extreme cases.
- L=16: signed star. If both inward/outward counts d,r are positive,
  d+r=16 and no hub with score in [d,31-r] would partition host into at
  most 2d-1 low-indegree and 2r-1 low-outdegree vertices by induced
  averaging. This is impossible. Pure signs follow by the maximum
  score of the proper sign being at least 16.

## Exact middle-strata procedure
Delete every original leaf to form the heart. Record only inward
multiplicities of interchangeable original leaves at each parent;
enumerate actual internal orientations fixing one edge to remove
global reversal. This exhausts all orientations, with unrelated
automorphism aliases removed at the smaller signed-residue stage.
The exact Dross–Havet gamma is the heart root charge plus 2I minus
the first-inleaf credit, using its one-edge reroot relation to
recover leaf roots. See FOUR-STRATA-PROOF.md for this and the
proper-cap, both-side directed median path proof.

Ordinary rooted signed branch queues give each potential pivot's
compatible indegree interval. Any host evading them has every degree
in the complement of the union. Necessary nondecreasing score sums
(internal prefix arc counts and total496) are checked by DP; equal
value batches need only endpoint checks by concavity. If that score
range forces semidegrees a,b, trim t=16-min(a,b) original leaves to
greedily seat the connected core. With r leaves pending, restoring
a leaf at a parent with at least 17-r-s already embedded opposite
neighbors gives an unused compatible seat, for sign semidegree s.
The algorithm checks a corresponding exact reverse trim order.

Final adaptive windows have exact model counts 2,4,17,108,1343,25096
at widths 3 through 8. For any actual host, choose a contiguous
window of the successful width at the common exterior split in
a maximum-forward order. The model-dependent actual core injection
is independently replayed from its arcs; both signed exterior
prefix deadlines follow from median feedback after subtracting
known compatible core positions. All capacity jobs are proper
components of the target (sizes <=16), using the authority map
in CAPS.md; no order-17 premise, 16/30 premise, or D18 zero
dependency enters.

Prior context: [Mat's order16 proof](https://aixiv.online/abs/2611.03526)
is only an independent enumeration comparison, not a proof premise.

The dated finite baseline located in our literature check is Ahmet
Tahir Mat, *Computer-assisted verification of Sumner's conjecture
through order sixteen*, 30 Nov 2026, Zenodo DOI
[10.5281/zenodo.24663659](https://doi.org/10.5281/zenodo.24663659),
indexed at [aiXiv:2611.03526](https://aixiv.online/abs/2611.03526).
Its order16 census of 120,441,076 reversal classes is reproduced
by CENSUS16.log, independently from the smaller shape generator.
We do not claim exhaustive priority or an end-to-end Lean result.
