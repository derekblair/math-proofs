# Five prescribed circuits with a spanning-tree complement

[Paper](../../preprints/prescribed-cdc/paper.pdf) · [Main results](../MathProofs/PrescribedCDC.lean) · [Declaration audit](../PrescribedCDCAudit.lean) · [Verification](../../VERIFY-186.md)

**[CONDITIONAL]** Import `MathProofs.PrescribedCDC`. The theorem `PrescribedCDC.of_register` proves both conclusions of Theorem 1 given the single equality `MarkedTreeCut.FivePalette.Register.accepted = true`. The equality concerns fixed data, independent of the graph. The [external check](../../research/prescribed-cdc-register/) supplies computational evidence.

## Graph interface

* `G` is a finite simple graph, cubic at every vertex. `Circuits G Q` gives five closed walks satisfying `IsCycle`, disjoint supports for distinct indices and exactly the prescribed edge set `Q`. The edges of the tree `T` and of `Q` form a disjoint partition of the edges of `G`.
* A Boolean partition whose two shores each contain a cycle must have at least four crossing edges. Both cycles are measured in `G`. The cut sum counts each undirected edge once.
* `ContractedFlow T c` gives a symmetric, nonzero pair of bits on each tree edge. It sums to zero at each vertex outside the circuits and collectively over the vertices of each individual circuit. An edge internal to one contracted class contributes twice. Parallel surviving edges retain separate identities.
* `FiveCover` requires five even indicators with pointwise weight exactly two. The last is `cycleBit Q`. The union of the five circuits forms a single prescribed layer.

## Proof map

| Stage | Lean code and result |
|---|---|
| Recover the marks | [Prescription](../MathProofs/PrescribedCDC/Prescription.lean) and [WalkCycleIndex](../MathProofs/PrescribedCDC/WalkCycleIndex.lean) prove degree two along each circuit, degree zero or two everywhere, and `Circuits.labels` for the tree leaves. |
| Transfer the cut condition | [CubicCutLift](../MathProofs/PrescribedCDC/CubicCutLift.lean) and [CubicTreeDecomposition](../MathProofs/PrescribedCDC/CubicTreeDecomposition.lean) turn the cyclic cut bound into robustness and transport a tree solution back to physical edges. |
| Assemble the layers | [UnindexedCubicCover](../MathProofs/PrescribedCDC/UnindexedCubicCover.lean) recovers cyclic orders. [ChartCoverAssembly](../MathProofs/PrescribedCDC/ChartCoverAssembly.lean) extends the two flux bits. [FundamentalEven](../MathProofs/PrescribedCDC/FundamentalEven.lean) and [CoverAlgebra](../MathProofs/PrescribedCDC/CoverAlgebra.lean) prove evenness and the edge multiplicities. |
| Normalize the boundary | [ParityBridge](../MathProofs/PrescribedCDC/ParityBridge.lean) recovers the fifth coordinate. [FivePaletteSemantics](../MathProofs/PrescribedCDC/FivePaletteSemantics.lean) gives the two orientations and the profile intersection test. [CutSemantics](../MathProofs/PrescribedCDC/CutSemantics.lean) minimizes over the two sides of each fork. |
| Rule out obstructions | [RichPropagation](../MathProofs/PrescribedCDC/RichPropagation.lean), [AmbientCatalogue](../MathProofs/PrescribedCDC/AmbientCatalogue.lean) and [ClosureBridge](../MathProofs/PrescribedCDC/ClosureBridge.lean) descend to a first rich fork and rotate the split. Each of three arms would have size at most eight, yet a pair would give at least 248 points and at most 128. |
| Reduce to finite data | [Finite](../MathProofs/PrescribedCDC/Finite.lean) proves `Valid.solver` by exact profile equality and monotone upper bounds on all 32 cuts. This discharges the tree induction and the terminal criterion of [FiveTerminalBridge](../MathProofs/PrescribedCDC/FiveTerminalBridge.lean). |
| Reduce the number of tests | [Transport](../MathProofs/PrescribedCDC/Transport.lean) and [Orbits](../MathProofs/PrescribedCDC/Orbits.lean) move both operands by a common permutation. [Reduction](../MathProofs/PrescribedCDC/Reduction.lean) proves richness invariance, leaf coverage, the dense case by pigeonhole, and the numerical gap by counting missing points. |
| Instantiate | [Encode](../MathProofs/PrescribedCDC/Encode.lean) reads [rows.txt](../MathProofs/PrescribedCDC/rows.txt) into numeric literals. [Register](../MathProofs/PrescribedCDC/Register.lean) defines the exact remaining computation. `first_pair` proves the seed cases by kernel reduction. `test_sound` works for any tail satisfying the given checks. |

## Remaining equality

The first row is the mathematical leaf with mark 4. The tail is decoded in blocks of up to 256 entries. In each entry the first 256 low bits give the point set, followed by 32 three-bit cut bounds. A leading one marks the end of a block. The elaborator supplies data only.

`Pending` covers the seed against the tail and every tail row against the whole register. `Orders` restricts to cardinalities summing to at most 256 outside the range where one size is at most 8 and the other at least 248. For every remaining relative permutation, `PairTest` demands closure of thin joins and the terminal implication. See the [receipt](../../VERIFY-186.md) for exact counts and the formal boundary.

A different certificate can instead use `PrescribedCDC.of_checked_table` for an expanded list or `PrescribedCDC.of_relative_check` for representatives. Neither theorem assumes a solver for fewer marks.
