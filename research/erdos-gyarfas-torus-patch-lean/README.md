# Lean certificate for the four-hexagon patch

An independent Lean 4.35.0 kernel accepted the byte-exact
`lean/MathProofs/ErdosGyarfas/TorusPatch.lean` (SHA-256
`0eb7ee89f8bd63c623a8801f4387d6327bdd522818884c5bca82b833804fa49d`).
It checks the four six-edge faces, all unit honeycomb incidences,
the 24 edge occurrences and their multiplicities, the 17 patch
vertices, and one simple ordered 16-cycle whose edges are precisely
the multiplicity-one boundary. It proves the finite BFS agrees with
the inductive bounded reachability relation, and the marked root
has radius exactly four inside the patch. The main statements use
`propext`, `Classical.choice`, and `Quot.sound` only; there is
no `sorryAx` or `native_decide`.

Re-run with `lake env lean MathProofs/ErdosGyarfas/TorusPatch.lean`
from the repository's `lean` directory. This checks exact lattice
combinatorics, not the patch's geometric placement in a cap or
the full toroidal theorem.
