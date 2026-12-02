# Original-label signed star and fully crossed radius-two host embeddings (Lean stage)

Install no dependencies from this packet. Add the source at
`lean/Mathproofs/Combinatorics/TournamentDiameterFourOriginalLabels.lean` over
Lean-green #271 with Encoding, CrossedUnsorted and SignedStar. Replay within
the repository's Lean project:

    lake build Mathproofs.Combinatorics.TournamentDiameterFourOriginalLabels
    lake env lean Mathproofs/Combinatorics/TournamentDiameterFourOriginalLabels.lean

The six public proof declarations carry explicit #print axioms lines. Require
exact pinned full CI and standard axioms only before claiming verification.
A full diameter-four embedding is not asserted.

The star and fully crossed layout lemmas construct equivalences with exact
signed ordinal bundles, prove the all-pair arc iff, and express the original
graph's true finite order precisely. Fully crossed sources and sinks come from
actual original core adjacency and directed edges, and their nonempty
bundles come from actual original second-level neighbors. A host at or above
2*n-2 is handled by selecting exactly the sharp-size subhost when necessary,
then composing the category copy with the original-label bijection and the
subhost inclusion.

The top-level raw-edge branch starts from an arbitrary actual finite simple
tree and its arc relation, with an original graph center satisfying a star
or fully-crossed predicate; no indexed graph shape, bundle data, or host
placement is demanded. This is not yet the all-orientation diameter-four
theorem: pure cores with aligned leaves and mixed cores with aligned leaves
still need their actual median-order placements.
