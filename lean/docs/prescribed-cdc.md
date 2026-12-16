# Five prescribed circuits with a spanning-tree complement

[Paper](../../preprints/prescribed-cdc/paper.pdf) · [Main results](../MathProofs/PrescribedCDC.lean) · [Declaration audit](../PrescribedCDCAudit.lean) · [Verification](../../VERIFY-186.md)

**[CONDITIONAL]** Import `MathProofs.PrescribedCDC`. The theorem `PrescribedCDC.of_tail` proves both conclusions of Theorem 1 given `MarkedTreeCut.FivePalette.Register.tailClosed = true`. This single equality concerns closure of thin products between non-seed entries. Terminal contact and all leaf comparisons are now theorems. The [external replay](../../research/prescribed-cdc-register/) supplies evidence for the outstanding equality.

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
| Exchange the operands | [Stability](../MathProofs/PrescribedCDC/Stability.lean) proves `Register.rows_stable` by checking the stem symmetry on every packed block, and `join_comm_stable` by reversing the fork. |
| Handle leaves | [Seed](../MathProofs/PrescribedCDC/Seed.lean) proves `Register.leaf_pass` for every mark and every row in the tail. It checks six cuts in parallel across each block and applies the size gap to the possible exceptions. |
| Discharge entire permutation classes | [Contact](../MathProofs/PrescribedCDC/Contact.lean) proves the contact tests using colour multiplicities, cut counts and complete lines. [Fullness](../MathProofs/PrescribedCDC/Fullness.lean) uses two pigeonhole arguments on line widths to prove the product full. |
| Combine the reductions | [Screening](../MathProofs/PrescribedCDC/Screening.lean) proves `Register.accepted_of_residual`. The original equality and the encoded data are unchanged. |
| Verify the bit columns | [Packing](../MathProofs/PrescribedCDC/Packing.lean) and [ContactFields](../MathProofs/PrescribedCDC/ContactFields.lean) relate each live column bit to a point or cut bound in the original register. |
| Prove terminal contact | [ContactCheck](../MathProofs/PrescribedCDC/ContactCheck.lean) checks a monotone formula on every entry and its dual under all 120 permutations. [ContactProof](../MathProofs/PrescribedCDC/ContactProof.lean) proves the tail implication by induction. [Closure](../MathProofs/PrescribedCDC/Closure.lean) proves `Register.terminal` for arbitrary labelled pairs, including leaves. |
| Prove leaf closure | [LeafSlots](../MathProofs/PrescribedCDC/LeafSlots.lean) validates witness positions. [LeafProduct](../MathProofs/PrescribedCDC/LeafProduct.lean) checks both orientations and four thresholds on every mask. [LeafCoverage](../MathProofs/PrescribedCDC/LeafCoverage.lean) and [LeafCheck](../MathProofs/PrescribedCDC/LeafCheck.lean) prove `Register.Packed.leaf_joins` for every mark and every thin tail row. |
| Combine | [Tail](../MathProofs/PrescribedCDC/Tail.lean) proves `Register.accepted_of_tail`. It connects the last sufficient test to the original register equality without changing the graph statement. |

## Remaining equality

The first row is the mathematical leaf with mark 4. The tail is decoded in blocks of up to 256 entries. The 256 low bits of each field give the points, followed by 32 three-bit cut bounds. The elaborators supply data only.

The original `Pending` test in `Register.accepted` covers 30,083,865,240 orders after the size and seed shortcuts. The intermediate `Register.residual` test covers 838,927,590 orders across the terminal and closure clauses. The new `Register.tailClosed` test is the diagonal and strict upper triangle of `JoinTest` on the non-seed entries. It suffices to consider two thin inputs of combined size at most 256 when the width test does not imply fullness.

The [external count](../../research/prescribed-cdc-register/README.md#counting-the-remaining-tests) gives 715,692,000 orders for this final test. For each product, prove fullness or exact membership up to permutation with all 32 cut bounds dominated. See the [verification report](../../VERIFY-186.md) for details.

A different certificate can instead use `PrescribedCDC.of_checked_table` for an expanded list or `PrescribedCDC.of_relative_check` for representatives. Neither theorem assumes a solver for fewer marks.
