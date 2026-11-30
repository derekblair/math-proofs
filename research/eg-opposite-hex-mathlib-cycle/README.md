# Opposite-hex charts lift to Mathlib simple cycles

Replay `lake env lean /path/to/OppositeHexGraphLift.lean` in a checkout of Mathlib at `a3a10db0e9d66acbebf76c5e6a135066525ac900` with Lean 4.27.0 (only Mathlib's SimpleGraph.Paths import). The source is standalone and includes the exact finite checker, not a copy of a saved compiled artifact.

- `OppositeHexAtlas.literalCycle_to_walk`: ordinary Lean. Given a certified numeric `LiteralCycle`, a map into the vertex type of an actual `SimpleGraph` that preserves each chart edge and is injective *on used chart-edge endpoints*, there is a `G.Walk u u` satisfying `Walk.IsCycle` of exactly the literal tape length. No global Nat injection into finite vertices is assumed. The proof recursively constructs a walk from the cyclic adjacency list, uses Nodup of the mapped support, and proves that the initial edge does not occur in the rest of the path.
- `chart_edge_mem` characterizes the de-duplicated graph edge list by exact facial edge incidence; `mem_slot_old_or_fresh` and `mem_appendCases` give the slot case classification and product coverage. These are ordinary proofs.
- `verified_choices_to_mathlib` composes this bridge with the exact native atlas and produces an actual Mathlib cycle of length 4, 8 or 16 for all admissible checker inputs. Its only nonstandard axiom dependencies are those of the native census (`Lean.ofReduceBool`, `Lean.trustCompiler`). Even if the witnessed cycle appears after only the first flank, the labeling hypotheses may be supplied on the larger five-face chart.

The extraction and renaming of actual topological face boundaries to these numerical chart hypotheses is not formalized. No entire Euler-genus bound or unrestricted conjecture is claimed.
