# Exact exclusion in chart 99

The eight-residue right-three-plane partition closes chart 99,
Walsh weight 85, with 11 corrections. It covers 94,608,150,754
nominal ordered pairs before filtering. All eight residues passed
provenance and block checks. An independent quota audit reconstructed
the 3,530 physical mean calls from 3,473 pins. None survived.

Replay with `bash run-sharded-durable.sh 99 11 85 8 m31-right-three-planes`.
The cumulative ledger now has 150 of 167 completed chart/correction
rows (51/58 at 10 corrections, 46/49 at 11, and 53/60 at 12).
Chart 12 is not counted. This is external exact computation in
the rank-eight, 31-point branch with ambient weight 136,
half-distance 158 and minimum 11. It is not a Lean certificate
or a resolution of the conjecture.
