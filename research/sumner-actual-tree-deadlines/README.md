# A median deadline embedding of the actual oriented tree

`SumnerTree.actualTreeEmbedsFromDeadlines` composes the exact orientation decomposition with the directed median-order deadline allocator and transfers the injective, directed arc-preserving embedding back to the original vertex type. Its conclusion also preserves the supplied core placement. Inputs are an actual Mathlib tree, a connected induced core, a one-way orientation of each actual edge, a maximal-forward nodup ordered host, a core placement with per-point positions, explicit two-side branch orders/deadlines, and a local embedding guarantee on large enough host pools for each actual complementary component.

This does not claim the existence of certificates for every tree, certification of arbitrary local bounds, or a complete finite roster. Run with pinned Lean 4.27.0 / Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900: `lake env sh /path/to/replay.sh`.
