# Finite tournament Hall repair in Lean

The module [TournamentHallRepair](../../lean/Mathproofs/Combinatorics/TournamentHallRepair.lean) formalizes the local counting and allocation step behind the last eight-leaf case in [the computer-assisted order-18 proof](https://github.com/derekblair/math-proofs/pull/266). It does not assume that theorem and does not prove the full embedding theorem.

For a tournament relation on a finite subset, the low-indegree set has at most 2r+1 vertices when the degree cutoff is r. An exact count of excluded sink candidates then gives a source-pool/inward-pool union big enough for Hall. The final lemma selects disjoint bundles of the two prescribed sizes. The host-specific step constructing the heart and selecting the high-degree anchor remains in the written proof.

Replay from `lean/`: `lake env lean Mathproofs/Combinatorics/TournamentHallRepair.lean`. There are five explicit axiom audits. Do not infer full formal verification of #266 from this file.
