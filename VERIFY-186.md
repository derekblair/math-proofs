# PR #186 · Five prescribed circuits with a spanning-tree complement

**PARTIAL.** The proof of [Theorem 1](preprints/prescribed-cdc/paper.pdf) in Lean still requires one fixed finite equality. Terminal contact, all leaf products and the graph reduction have passed fresh kernel replay. Thin closure for non-seed pairs remains open. A separate C++ computation passed the finite tests. Its exit status carries no proof authority in Lean.

[Source](preprints/prescribed-cdc/paper.tex) · [Lean statement](lean/MathProofs/PrescribedCDC.lean) · [Proof map](lean/docs/prescribed-cdc.md) · [Audit](lean/PrescribedCDCAudit.lean) · [Data](lean/MathProofs/PrescribedCDC/rows.txt) · [Replay](research/prescribed-cdc-register/)

## Claim and scope

The [original claim](research/prescribed-cdc-robust-five/PROOF.md) concerns a finite cyclically four-edge-connected cubic graph, exactly five vertex-disjoint prescribed circuits and a spanning tree left by deleting their edges. The Lean interface uses `SimpleGraph`. It quantifies over all finite vertex types and all such partitions. A cyclic cut is a Boolean bipartition with a cycle on each shore. The size threshold is four. There is no bound on tree depth, order or circuit length.

`PrescribedCDC.of_tail` has the same graph hypotheses as `PrescribedCDC.of_register` and concludes both of the following.

1. A nowhere-zero Klein-four flow on the contraction. The function is given on surviving tree incidences, symmetric on their endpoints, with zero sum at each uncontracted vertex and at each circuit as a whole. This representation retains loops and parallel surviving edges.
2. A five-cycle double cover. Each of the five edge indicators is even, every edge has total multiplicity two, and the fifth indicator is exactly the prescribed union. The proof derives the cycle orders, leaf labels and even extension internally.

Neither the general conjecture nor the six-mark follow-up material is asserted. The register here retains pair-period profiles and uses no four-mark solver.

## Exact remaining obligation

The following equality is the sole additional hypothesis of [`PrescribedCDC.of_tail`](lean/MathProofs/PrescribedCDC.lean).

```lean
MarkedTreeCut.FivePalette.Register.tailClosed = true
```

[Tail](lean/MathProofs/PrescribedCDC/Tail.lean) defines this as the decision of the diagonal and the strict upper triangle of [`Register.JoinTest`](lean/MathProofs/PrescribedCDC/Closure.lean) on the 53,304 non-seed entries. For a pair `a,b` of thin representatives with at most 256 points in total that fails the sufficient [width test](lean/MathProofs/PrescribedCDC/Fullness.lean), the remaining assertion for **each** relative permutation `e` is

```lean
(a.join (b.act e)).points = Finset.univ ∨
  Represents Register.rows (a.join (b.act e))
```

Here the namespace is `MarkedTreeCut.FivePalette`. A witness for the second alternative must occur in the register. After relabelling, its points must equal the exact two-orientation product and its bounds must dominate the fork on all 32 masks. Point inclusion alone would be insufficient. The [external count](research/prescribed-cdc-register/README.md#counting-the-remaining-tests) gives 5,964,100 representative pairs and **715,692,000 relative orders** before identifying duplicate images. Of these, 118,972,303 products are non-full in a separate C++ computation. The counts do not include the expense of finding and checking the witnesses.

The implications `accepted_of_tail`, `accepted_of_closure` and `accepted_of_residual` retain the original [`Register.accepted`](lean/MathProofs/PrescribedCDC/Register.lean) and data. No terminal hypothesis or leaf-product test occurs in `tailClosed`. A direct trial of `apply accepted_of_tail` followed by `decide +kernel` on the original goal reached the 50-second limit (exit 124). Theorem 1 remains conditional in Lean.

## What the kernel now proves

**Terminal contact.** [`Register.terminal`](lean/MathProofs/PrescribedCDC/Closure.lean) proves `a.Pass b` for any two entries of `orbit rows`. A compatible pair intersects or has the exceptional rich/thin sizes. It does not assume closure. For the tail, the [certificate](lean/MathProofs/PrescribedCDC/contact.txt) is a monotone formula with 24,410 leaf occurrences and 24,409 binary operations. The left interpretation holds for every stored tail row. Its dual holds for all 120 permutations of every tail row. Induction in [ContactProof](lean/MathProofs/PrescribedCDC/ContactProof.lean) descends to one common leaf, giving a shared point, a low cut, or the size gap. [Seed](lean/MathProofs/PrescribedCDC/Seed.lean) and the proved first pair supply the leaf cases.

[ContactCheck](lean/MathProofs/PrescribedCDC/ContactCheck.lean) verifies the 352 columns of the transposed data against the original 209 packed blocks. [ContactFields](lean/MathProofs/PrescribedCDC/ContactFields.lean) proves that each register entry has a live position and recovers its points and cut costs. The size flags apply only at three small and five large positions. Their cardinalities are proved by kernel decision. No assertion of the search program is trusted.

**Leaf products.** [`Register.Packed.leaf_joins`](lean/MathProofs/PrescribedCDC/LeafCheck.lean) covers all five marks against every thin tail representative. The [witness sheet](lean/MathProofs/PrescribedCDC/leaf.txt) gives 20,190 comparisons in 644 batches. [LeafSlots](lean/MathProofs/PrescribedCDC/LeafSlots.lean) proves that each live witness position denotes a real entry. [LeafProduct](lean/MathProofs/PrescribedCDC/LeafProduct.lean) checks the two inverse images of each output point and four cost thresholds on every mask. [LeafCoverage](lean/MathProofs/PrescribedCDC/LeafCoverage.lean) proves that any partner omitted for a mark must contain a full line. The kernel has thus also checked the coverage of the sheet.

| Stage | Externally counted relative orders |
|---|---:|
| Original `accepted` after the seed pair and size shortcuts | 30,083,865,240 |
| Earlier `residual` after symmetry and contact and fullness tests | 838,927,590 |
| Terminal tests within `residual`, now proved | 130,650,360 |
| Of those, orders also requiring a thin join | 7,434,960 |
| Leaf joins, now proved | 20,190 |
| Remaining non-seed thin joins in `tailClosed` | 715,692,000 |

The overlap is counted once in `residual`. The terminal and leaf theorems hold irrespective of the external counts.

## Fresh local verification

The [PR](https://github.com/derekblair/math-proofs/pull/186) branch began at `e229b8afe0831fb0b57d86b43fda58f3c4773e08` with master `8f73672eb43ffd53f57d53417920a7250333fcf0` already present. The fresh archive at `74d8997790e63838ecc5d39c2a09d2b4f26156ad` contains both certificates. The family directory has Git tree `a2bf7a6b63df5e0ac2dc64cf50f505b5a5346b1e`. Master advanced during replay. Merge `63b404607956950eeb150174d80d835a02df0040` incorporated `a2c2aa55891db534cfbf7047acb494dabe74bf93` through #165. Both shared files retain every line from both parents. Of 70 archived inputs only the repository-level `lean/Mathproofs.lean` changed. That file was scanned again. Every compiled source, data file and dependency pin is byte-identical to the fresh build.

The build used elan, the repository's Lean 4.35.0 pin (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine cached package revisions matched the manifest and had clean tracked files. The search path contained a new empty output directory and the eight dependency library directories. The unused Cli package required no library. Builds used `flock /tmp/math-lean-build.lock` with a 100 GiB floor. The minimum free space recorded in the final Lean build was 1,631,271,976,960 bytes.

| Check | Result |
|---|---|
| Word scan for `sorry`, `admit`, `native_decide` | 0 hits in 65 Lean sources, comprising the 62 family modules, audit, repository umbrella and Lake configuration |
| Fresh family build and audit | All 62 modules plus the audit compiled with `--trust=0 -DwarningAsError=true` |
| Named `#print axioms` | 57 checks, including `Register.terminal`, `Register.Packed.leaf_joins`, `Register.accepted_of_tail` and `PrescribedCDC.of_tail` |
| Full module audit | 1,295 declarations, of which 857 have theorem information, including generated declarations |
| Axiom union | 3 standard axioms, `propext`, `Classical.choice`, `Quot.sound`. No local or nonstandard axioms |
| Negative replay control | Missing submodule correctly failed to resolve |
| `leanchecker -v MathProofs.PrescribedCDC` | Exact match on all 62 family modules, exit 0 |

The umbrella import is registered in [Mathproofs.lean](lean/Mathproofs.lean). The fresh build scope is this proof family and its audit. It excludes unrelated umbrella modules and the original historical research experiments. The 376 historical Lean files under `research/prescribed-cdc-*` remain unchanged. They contain 40 occurrences of `native_decide` in 16 files, including the earlier closure and terminal experiments. None is imported by the integrated family. The port reuses the mathematical arguments of the original graph, tree, cut and palette modules with local imports and updates for the repository pin.

## Reproduction

From a fresh archive, in `lean/`, use an empty output path `OUT` and set `DEPS` to the colon-separated library directories from the pinned dependencies. The following is the successful build order. The audit traverses every constant in each family module and rejects any unapproved dependency found by `collectAxioms`.

```bash
set -eu
export PATH="$HOME/.elan/bin:$PATH" LEAN_PATH="$OUT:$DEPS"
exec 9</tmp/math-lean-build.lock
flock 9
mkdir -p "$OUT/MathProofs/PrescribedCDC"
build() {
  test "$(df --output=avail -B1 . | tail -1)" -gt 107374182400
  lean -R . --trust=0 -DwarningAsError=true -o "$OUT/$1.olean" "$1.lean"
}
for m in CircuitPrefix CircuitRoutingChart CoverAlgebra FundamentalEven GraphCoverLift \
  TreeEdgeIncidence TreeOrientation CutSemantics TreeBranching ShapeLeaves FluxSemantics \
  FlowOnTree CutOnTree Tripod ClosureBridge RobustGraphLift PhysicalCutCount QuotientFlowLift \
  SolverLift PhysicalMarkFlux ChartCoverAssembly CubicCutLift CubicTreeDecomposition \
  CubicChartSolver CircuitIndex ChartFromOrder WalkCycleIndex UnindexedCubicCover \
  AmbientCatalogue ParityBridge FivePaletteSemantics RichPropagation FiveTerminalBridge \
  Finite Prescription Transport Orbits Reduction Encode Register \
  Stability Contact Fullness Seed Screening Packing ContactSyntax ContactData \
  ContactEval ContactCheck ContactFields ContactProof Closure LeafGroups LeafSlots \
  LeafInverse LeafProduct LeafCoverage LeafData LeafCheck Tail
do
  build "MathProofs/PrescribedCDC/$m"
done
build MathProofs/PrescribedCDC
build PrescribedCDCAudit
if leanchecker -v MathProofs.PrescribedCDC.Missing; then exit 1; fi
leanchecker -v MathProofs.PrescribedCDC
```

## External evidence

The [C++20 generator and verifier](research/prescribed-cdc-register/README.md) were compiled separately with GCC 16.2.1 at `-O3 -march=native -Wall -Wextra -pedantic -Werror`. Regeneration matched the register byte for byte. The independent reader checked 53,305 representatives (4,039 thin), 5,391,401 distinct labelled images and five leaves. It tested both operand orders. It skipped only the dense size range before examining 24,277,470,756 of 287,388,630,305 pairs. Of 1,349,502,915 thin joins, 166,016,410 needed a lookup and bound comparison. Of 996,120,245 disjoint pairs, just 27 passed the cut filter. All 27 fell in the numerical gap proved safe by `separated_pair`. There were zero failures.

This pass repeated the independent replay against the unchanged register with identical output. These counts use distinct right images and include the gap and seed tests. The open Lean test retains all 120 permutations of each surviving non-seed pair. The two new certificate generators reproduced the committed files byte for byte. An independent C++ search also reproduced the Python leaf witnesses. Two negative controls rejected a seed-only register missing its two-mark product and a two-entry register with the second row's cut bounds replaced by zeros.

| Artifact | SHA-256 |
|---|---|
| Register | `f1ddc5e1962289440c470c4efe4b6e57a8bc660c6a0adfec79ddd6600d16fcce` |
| Contact formula | `3a2dc9150336d44bc32d519e77202bad1b6d2bd3841261fa17d491c75a5c2913` |
| Leaf witnesses | `86b06b9e36dfc099756602b93ec19087393365fa8085b4779e33d77b8dd4494c` |
| Paper source | `d29b103047a6b837d2610748c24a3b6f062d0f7649ef0dce652991234f5d5146` |
| Paper PDF, 7 pages | `c95c719cf95ce650ee0e0703c4b025d7a3bbcc37c39c999043a94e2eca454e46` |

Two builds in separate empty directories used Tectonic 0.17.0, cached resources, untrusted mode and `SOURCE_DATE_EPOCH=1797292800`. Their PDF files were byte-identical. Both passed `qpdf --check`. The committed PDF matches both builds and embeds all 14 fonts. All pages were inspected.
