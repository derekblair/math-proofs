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

After importing `MathProofs.PrescribedCDC`, the sole additional premise of `PrescribedCDC.of_register` is

```lean
MarkedTreeCut.FivePalette.Register.accepted = true
```

This is a closed Boolean for the committed data. [Register](lean/MathProofs/PrescribedCDC/Register.lean) defines it as the decision of `Pending rest`. The kernel already proves representation of all leaves, the first pair of leaves in every relative order (`first_pair`), simultaneous transport and richness preservation, all cases with total size above 256, and every pair having sizes at most 8 and at least 248 in either order. A thin profile misses a point in each column, so it has at most 240 points. The remaining tests range over ordered representative pairs involving a non-seed row, outside those size shortcuts, with every relative permutation of the five marks. They require both of these statements.

* **Thin closure.** If both operands are thin, their exact two-orientation product is full or equals the points of a permuted entry dominating the fork bounds at all 32 masks.
* **Terminal condition.** If the two bounds sum to at least four for every nonempty proper mask, the profiles intersect or meet the exceptional rich/thin size condition. Outside the excluded sizes this requires an intersection.

The size histogram gives 250,698,877 ordered representative pairs after the exclusions, hence 30,083,865,240 relative orders before identifying duplicate images. The reference Lean definition searches the register for a dominating witness. A direct `decide +kernel` trial with a 50-second limit produced no proof. No compiler-backed decision or extra axiom replaces that proof. A faster checker would need a Lean correctness proof connecting its result to these tests.

## Fresh local verification

The starting [PR](https://github.com/derekblair/math-proofs/pull/186) head was `406bff6e72ec9a4abb038d1d051d5df0835b5d6c`. First merge `4ee6f480b9c702b6317a4fa1a8ca84093aa14fb1` included master `b587f10d13a2a6b209d7b8a7d5fab533466c6459` through #184. Lean sources and data were checked from a clean archive of `9d2fe6d245c632edaf60762c6540078548fd8cdb`. Paper and documentation commit `ae938152313368694945b7549ab3df47ab6891e7` preserved every archived Lean build input byte for byte. The family directory has Git tree `d59b9689ef0320ce8ef2499ad8f0109d422a03ea`.

The build used elan, the repository's Lean 4.35.0 pin (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine cached package revisions matched the manifest and had clean tracked files. The search path contained a new empty output directory and the eight dependency library directories. The unused Cli package required no library. Builds used `flock /tmp/math-lean-build.lock` with a 100 GiB floor. The minimum free space recorded in the final Lean build was 1,633,119,526,912 bytes.

| Check | Result |
|---|---|
| Word scan for `sorry`, `admit`, `native_decide` | 0 hits in 44 Lean sources, comprising the 41 family modules, audit, repository umbrella and Lake configuration |
| Fresh family build and audit | All 41 modules plus the audit compiled with `--trust=0 -DwarningAsError=true` |
| Named `#print axioms` | 18 checks, including `PrescribedCDC.of_register` |
| Full module audit | 754 declarations, of which 493 have theorem information, including generated declarations |
| Axiom union | 3 standard axioms, `propext`, `Classical.choice`, `Quot.sound`. No local or nonstandard axioms |
| Negative replay control | Missing submodule correctly failed to resolve |
| `leanchecker -v MathProofs.PrescribedCDC` | Exact match on all 41 family modules, exit 0 |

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
  Finite Prescription Transport Orbits Reduction Encode Register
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

These counts use distinct right images and include the gap and seed tests. The Lean formulation quantifies over all 120 permutations but omits the proved gap and seed cases. Two negative controls rejected a seed-only register missing its two-mark product and a two-entry register with the second row's cut bounds replaced by zeros.

| Artifact | SHA-256 |
|---|---|
| Register | `f1ddc5e1962289440c470c4efe4b6e57a8bc660c6a0adfec79ddd6600d16fcce` |
| Paper source | `69becf1be24625bdf85427a3a19b003890023ee230b99a24b065478454f339f2` |
| Paper PDF, 4 pages | `0aed062fc1ee111c0c69556d133385410a169df3a0777e8efa4e5be9278527f1` |

Two builds in separate empty directories used Tectonic 0.17.0, cached resources, untrusted mode and `SOURCE_DATE_EPOCH=1797292800`. Their PDF files were byte-identical. Both passed `qpdf --check`. All four pages were inspected.
