# Projective cubic maps of edge-width five: local, not global, facial bounds

[First-collar proof](first-collar/PROOF.md) and [all-hex second-collar proof](hex-second-collar/PROOF.md) establish a scoped power-of-two cycle theorem. In a simple cubic 3-connected polyhedral map on the real projective plane with edge-width five, suppose one shortest essential cycle sees only faces of length at most nine. A power-of-two cycle then exists unless all five seam faces are hexagons and some second-collar face exceeds length eighteen. There is no condition on faces farther away; in particular this is not a consequence of the separate global size-ten theorem. The only part needing the second hypothesis is the all-hex case, and its final argument glues a 64-cycle.

These packets include small exhaustive arithmetic and path checks, not a Lean proof or a proof for all width-five maps. Two dihedral weighted collar patterns at second maximum nineteen survive the selected unchorded motif check; those are not graph counterexamples. No publication-priority claim.

Run `(cd first-collar && bash check.sh)` and `(cd hex-second-collar && bash check.sh)` to replay the two exact computations with Python 3.
