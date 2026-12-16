# PR #186 · Five prescribed circuits with a spanning-tree complement

**PARTIAL.** The proof of [Theorem 1](preprints/prescribed-cdc/paper.pdf) in Lean still requires one fixed finite equality. Both the graph reduction and the implication from that equality have passed fresh kernel replay. A separate C++ computation passed the finite tests. Its exit status carries no proof authority in Lean.

[Source](preprints/prescribed-cdc/paper.tex) · [Lean statement](lean/MathProofs/PrescribedCDC.lean) · [Proof map](lean/docs/prescribed-cdc.md) · [Audit](lean/PrescribedCDCAudit.lean) · [Data](lean/MathProofs/PrescribedCDC/rows.txt) · [Replay](research/prescribed-cdc-register/)

## Claim and scope

The [original claim](research/prescribed-cdc-robust-five/PROOF.md) concerns a finite cyclically four-edge-connected cubic graph, exactly five vertex-disjoint prescribed circuits and a spanning tree left by deleting their edges. The Lean interface uses `SimpleGraph`. It quantifies over all finite vertex types and all such partitions. A cyclic cut is a Boolean bipartition with a cycle on each shore. The size threshold is four. There is no bound on tree depth, order or circuit length.

`PrescribedCDC.of_register` concludes both of the following.

1. A nowhere-zero Klein-four flow on the contraction. The function is given on surviving tree incidences, symmetric on their endpoints, with zero sum at each uncontracted vertex and at each circuit as a whole. This representation retains loops and parallel surviving edges.
2. A five-cycle double cover. Each of the five edge indicators is even, every edge has total multiplicity two, and the fifth indicator is exactly the prescribed union. The proof derives the cycle orders, leaf labels and even extension internally.

Neither the general conjecture nor the six-mark follow-up material is asserted. The register here retains pair-period profiles and uses no four-mark solver.

## Exact remaining obligation

The original goal after importing `MathProofs.PrescribedCDC` is

```lean
MarkedTreeCut.FivePalette.Register.accepted = true
```

[Register](lean/MathProofs/PrescribedCDC/Register.lean) still defines this as the decision of `Pending rest`. It uses the same seed and the same 209 numeric blocks for the other 53,304 rows. The kernel already handles the seed pair in every order, relabelling, totals above 256 and the size gap (one size at most 8 and the other at least 248). The original test has 250,698,877 ordered representative pairs after these exclusions, or 30,083,865,240 relative orders. A direct kernel decision trial in the earlier verification did not finish in 50 seconds.

[Screening](lean/MathProofs/PrescribedCDC/Screening.lean) proves `Register.accepted_of_residual`. Thus the following **one sufficient equality** would give the original goal and both conclusions via `PrescribedCDC.of_residual`.

```lean
MarkedTreeCut.FivePalette.Register.residual = true
```

* [Stability](lean/MathProofs/PrescribedCDC/Stability.lean) checks the point-index formula and the stem symmetry on every block by kernel decision. It proves equality of the two operand orders for stable rows, including the cut bounds. Simultaneous relabelling then permits a triangular test with the diagonal retained.
* [Seed](lean/MathProofs/PrescribedCDC/Seed.lean) proves `leaf_pass` for **every** tail row and every mark. It checks six necessary mask inequalities in parallel across the register. A surviving row missing the leaf must contain every point outside a fixed six-element set of indices. The size gap applies. For joins, moving the leaf mark into the partner's coordinates leaves only five positions.
* [Contact](lean/MathProofs/PrescribedCDC/Contact.lean) proves that a surplus within a colour-multiplicity class, incompatible counts of cheap masks or a horizontal line against a rich partner settle the terminal test in every order. [Fullness](lean/MathProofs/PrescribedCDC/Fullness.lean) proves a sufficient condition for full products in every order by counting lines of complementary widths.

The [external census](research/prescribed-cdc-register/README.md#counting-the-remaining-tests) counts instances of the implications still to prove. The numbers here are independent measurements, with no claim of kernel verification of the counts.

| Surviving tests | Representative pairs | Relative orders |
|---|---:|---:|
| Leaf joins against thin tail entries | 4,038 | 20,190 |
| Thin closure in the tail | 5,964,100 | 715,692,000 |
| Terminal condition in the tail | 1,088,753 | 130,650,360 |
| Both tail tests on the same pair | 61,958 | 7,434,960 |
| Union including the leaf joins | 6,994,933 | 838,927,590 |

For **closure**, each exact two-orientation join of two thin inputs must be full or have exactly the points of a permuted register entry whose bounds dominate the fork at all 32 masks. For **terminal contact**, if the two bounds sum to at least four on every nonempty proper mask then the two profiles must intersect, since the numerical gap was already excluded. The counts include all 120 permutations per tail pair before deduplicating images. They omit the cost of evaluating the filters and, for non-full products, locating the required witness. The reference decision still searches the list of entries and their permutations. A direct trial of `apply accepted_of_residual` followed by `decide +kernel` on the original goal hit its 50-second limit (exit 124). There is no unconditional Lean proof of Theorem 1 in this branch.

A separate C++ count used explicit permutations to form the colour classes, enumerated the 16 width thresholds directly, and agreed with the Python counts. Forming the products for the surviving closure cases gave 118,972,303 non-full products among the 715,692,000 orders in the tail, plus all 20,190 leaf joins. Thus 118,992,493 orders require witnesses before identifying duplicate images. This measures the lookup problem for a future certificate. Any such certificate must justify membership, permutation, point equality and all 32 cut inequalities in Lean.

## Fresh local verification

The [PR](https://github.com/derekblair/math-proofs/pull/186) branch started this pass at `39c9bca92a2ef66ad6ee4c3e2de2f000a5a8ba5b`, which included master through #184. Merge `95fec0c2459f90c7e2d0cb5d9458e91a4ce2a64c` incorporated master `8f73672eb43ffd53f57d53417920a7250333fcf0` through #176, preserving both listings and imports. The fresh Lean build used an archive of `7a6d8cac9931313cd1912ba150fc641d2bf9b47e`. The family directory has Git tree `d35f0213b27c263aa66d61b74b3ffe86ebea8322`.

The build used elan, the repository's Lean 4.35.0 pin (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine cached package revisions matched the manifest and had clean tracked files. The search path contained a new empty output directory and the eight dependency library directories. The unused Cli package required no library. Builds used `flock /tmp/math-lean-build.lock` with a 100 GiB floor. The minimum free space recorded in the final Lean build was 1,632,286,121,984 bytes.

| Check | Result |
|---|---|
| Word scan for `sorry`, `admit`, `native_decide` | 0 hits in 49 Lean sources, comprising the 46 family modules, audit, repository umbrella and Lake configuration |
| Fresh family build and audit | All 46 modules plus the audit compiled with `--trust=0 -DwarningAsError=true` |
| Named `#print axioms` | 31 checks, including `Register.accepted_of_residual`, `PrescribedCDC.of_register` and `PrescribedCDC.of_residual` |
| Full module audit | 902 declarations, of which 588 have theorem information, including generated declarations |
| Axiom union | 3 standard axioms, `propext`, `Classical.choice`, `Quot.sound`. No local or nonstandard axioms |
| Negative replay control | Missing submodule correctly failed to resolve |
| `leanchecker -v MathProofs.PrescribedCDC` | Exact match on all 46 family modules, exit 0 |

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
  Stability Contact Fullness Seed Screening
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

This pass repeated the independent replay against the unchanged register with identical output. These counts use distinct right images and include the gap and seed tests. The Lean formulation quantifies over all 120 permutations but omits the proved gap and seed cases. Two negative controls rejected a seed-only register missing its two-mark product and a two-entry register with the second row's cut bounds replaced by zeros.

| Artifact | SHA-256 |
|---|---|
| Register | `f1ddc5e1962289440c470c4efe4b6e57a8bc660c6a0adfec79ddd6600d16fcce` |
| Paper source | `86002c24542fe0938f72747e051d6652f68f36c1dbb155004e5764e8db783c22` |
| Paper PDF, 5 pages | `41bcec9f2748dda217d1c1b510e37f2f2580a8b139bb5ea933b974e19abf41c3` |

Two builds in separate empty directories used Tectonic 0.17.0, cached resources, untrusted mode and `SOURCE_DATE_EPOCH=1797292800`. Their PDF files were byte-identical. Both passed `qpdf --check`. The committed PDF matches both builds and embeds all 14 fonts. All pages were inspected.
