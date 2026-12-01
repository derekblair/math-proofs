# Cubic facial links and nine-seat propagation

For any literal simple facial word in a CubicFaceSystem, FaceLink gives an injective assignment from its cyclic boundary-edge slots to the other facial indices. Exactly the center and chosen neighbor use each edge; their common vertices are exactly its two endpoints. No other face can occupy two slots, since that would force both distinct edges to have the same endpoint set. Consecutive distinct neighbors share the intervening boundary vertex and hence are dual-adjacent by the existing local-star theorem, including the wrap edge.

The actual link word has no duplicates, has the same length as the face word, consists of precisely all dual neighbors of the center face, and is a genuine cyclic word for dual adjacency. This does not assert that the link cycle is chordless or package an embedding-to-model extraction.

For any predicate on Fin 9, nonempty closure under addition of 2 reaches every slot. The proved corollaries rule out a singleton, and rule out any occupied slot if consecutive occupied slots are forbidden. The nine-slot theorem formalizes only this propagation/contradiction; the application-specific premises that H0 exists, the +2 transition, and exclusion of consecutive H0 must come from the separate geometric argument.

Replay with Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 and the earlier modules through HeptagonTree on LEAN_PATH. Run lean -o FaceLink.olean FaceLink.lean; lean AuditFaceLink.lean. COLD.log records fresh host compilation and independent import without warnings. Geometry uses the three standard axioms only; finite +2 propagation uses propext and Quot.sound, by decide without native oracle.
