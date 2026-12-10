# Lean: conservative clean-cycle transfer certificates

Lean 4.34.1 checks three local statements. Cubic degree saturation forces every neighbor of a prescribed ring vertex into its named ring/wing roster. Disjointness of the ports from that exact roster makes the cycle clean. Any port at distance two must occur in a finite candidate roster, which can omit a port only after its full adjacency is certified and misses the first shell. Unknown port neighborhoods are conservatively retained.

The specialized finite roster at order 57 is [15,16]. This is a reusable geometric checker, not a Lean proof that any finite search or broader Erdős–Gyárfás claim is complete. The caller must prove the saturation, adjacency, and neighborhood certificates in its application.

Replay `lean -j 1 CleanCycleCertificate.lean`. The saturation lemma has no axiom dependencies; the transfer/filter lemmas use propext and Quot.sound.
