# Three forced dual chords from avoiding length 16

The underlying result induced_triple_outer_sum constructs a genuine SimpleGraph cycle from three distinct facial words forming an induced dual path. Its perimeter is the sum of the three lengths minus four; if each adjacent pair has an unmarked face, its marked count is exactly the sum of the three counts. This uses the generic facial attachment theorem and the global fact that distinct faces sharing any vertex must share a dual edge.

With valid truncation ports and no actual simple 16-cycle in the truncated graph, triple_forces_chord16 forces dual adjacency between the endpoints whenever that induced boundary would have 16 in its lift interval. Named forms:
- P0–N0–P1/H0, where the induced boundary would be (15,1) or (16,0).
- Two distinct P0 faces neighboring N1, where the induced boundary would be (15,1).
- P1/H0–B0–B0, where the induced boundary would be (15,1) or (16,0).

The core model is CubicFaceSystem; actual facial incidences are required for the two edges of each path. There is no assumption of an independently supplied boundary, no topology-to-model extraction, and no claim to exclude all N0 configurations or prove Erdős–Gyárfás.

Replay with Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 and the earlier modules through LongB0Bridge on LEAN_PATH. Run lean -o TripleChords.olean TripleChords.lean; lean AuditTripleChords.lean. Fresh host compile and independent import passed with no warnings and only propext, Classical.choice, Quot.sound.
