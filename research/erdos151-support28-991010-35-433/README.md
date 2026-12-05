# (9,9,10,10) profile: one adjacent signed slice and a nonadjacent obstruction

This is a limited Erdős #151 order-62 support-28 checkpoint. It excludes
one signed exceptional configuration, family 35 status 433: exceptional
edges (01,02,23) have selected codegrees (4,3,3). The degree-nine
exceptions are 0,1 and the degree-ten exceptions 2,3.
The exact signed packet search inherits its completeness argument from
the earlier adjacent (9,9,10,10) packet. Relative to that script,
only a last-sign filter changed; the replay selects just status 433.
The two independently ordered packet searches each see 385 raw packets
and the same 249 unique labeled seeds. The exact signed-isomorphism
reduction fixes all four exceptions and gives 110 seed representatives.
The completion modes visit 898,526 and 914,241 nodes respectively.
Both reach at most 23 vertices, with zero cap and zero whole-terminal
counts. Both independently accept the Fano-flag positive control.

Separately P4-PROOF.md gives a local atlas-based nonadjacent result.
If the group shared by the two degree-ten exceptions has three reciprocal
bridges, it forms an induced P4, and both outside common receivers
are the same degree-nine exception. In particular, the total number
of reciprocal bridges is three in this branch. The only remaining
possible four-bridge nonadjacent architecture is identified there,
not excluded by this checkpoint. reciprocal-path.md gives the
boundary-color extension and exact scope of its corollaries.
Neither the full profile nor Erdős #151 is closed. No Lean claim.

Run ./replay.sh from the repository; it regenerates the three atlases
with the sibling support-28 atlas script. For standalone replay, use
--atlas-source SCRIPT or --atlas-dir DIRECTORY.
