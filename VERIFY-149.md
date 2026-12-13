# Verification Receipt — PR #149 (`research/sheehan-marked-three-cut`)

## Summary Verdict

- **Overall Bar Verdict:** `PARTIAL`
- **Why `PARTIAL` (exact formal boundary):**
  - **Proved unconditionally in Lean 4 (arbitrary finite simple graphs / loopless multigraphs, zero external axioms):**
    1. **Berman's Theorem 5 & Thomason's 1978 4-regular loopless multigraph parities** (`Multigraph.lean`, `Thomason.lean`): `Sheehan.Multigraph.berman_even_spanningTree_decomps`, `Sheehan.Multigraph.thomason_even_diff_ordered`, `Sheehan.Multigraph.thomason_even_diff`, `Sheehan.Multigraph.thomason_even_vertexSplit`, `Sheehan.Multigraph.thomason_even_total`, `Sheehan.Multigraph.thomason_even_same`, `Sheehan.Multigraph.exists_second_hamDecomp`, bundled in `Sheehan.thomason_fourRegular_parity_headline`.
    2. **Unconditional Six-Cut Two-Cycle Dichotomy** (`PortCut.lean`, `SixCut.lean`): `Sheehan.sixCut_twoCycle_second_hamilton` (either another all-6 Hamilton cycle or at least 9 distinct 2-element subsets of the 6-edge cut occurring as exact cut-edge sets of Hamilton cycles, allowing coincident cut ports) and `Sheehan.sixCut_twoCycle_exists_second`, bundled in `Sheehan.sixCut_twoCycle_headline`, backed by the kernel-checked 15-matching / 128-state table (`Sheehan.SixCutTable.all_128_support_eq_12`, `canonical_support_card_ge_twelve`, `any_ref_support_card_ge_twelve`) and `Sheehan.sixCut_odd_A_implies_path_support`.
    3. **Unconditional Four-Cut Marked-Edge Switching** (`FourCutSwitching.lean`): arbitrary arm orders, coincident ports allowed — mark-free side (`Sheehan.FourCut.fourCut_markFreeSide_second_hamilton`), universal `(1, 1, 1)` three-mark switching (`Sheehan.FourCut.fourCut_one_one_cut_second_hamilton`, bundled in `Sheehan.fourCut_unconditional_headline`), aligned `(2, 1)` switching (`Sheehan.FourCut.fourCut_aligned_two_one_second_hamilton`), and coincident-port aligned `(2, 1)` switching (`Sheehan.FourCut.fourCut_repeated_ports_two_one_second_hamilton`).
    4. **Unconditional Eight-Cut Alternating-Rectangle Switching & Odd-Shore Family** (`EightCutRectangles.lean`): exact single-switch characterization (`Sheehan.EightCutRectangles.single_switch_iff`), negative signed-cycle & opposite-sign pair criteria (`signed_cycle_second_hamilton`, `opposite_sign_pair_second_hamilton`), double-switch interlacing (`double_switch_interlacing_hamilton`, `double_switch_interlacing_second_hamilton`), same-pair order correlation (`same_pair_order_correlation_second_hamilton`), complete 6-pair criterion (`complete_six_pairs_second_hamilton`), exact pairwise-disjoint pool ear lemma (`disjoint_pool_switch_iff`, bundled in `Sheehan.eightCut_rectangles_pool_headline`), and explicit unbounded odd-length shore family of order `2k + 15` (`oddShoreOrder`, `oddShore_blue_disjoint_red`, `oddShore_realization_second_hamilton`).
    5. **Unconditional Eight-Cut Graph-to-Parity Reduction** (`EightCutParity.lean`): canonical 8-port relabeling (`exists_perm_canonical_fin8`), closure-parity equivalence (`all4Decomps_odd_iff_closureParity8`), Thomason split-parity identities (`eightCut_split_parity_pair`, `eightCut_split_parity_sum_s`), support extraction (`singletonSplit_nonempty_implies_support`, `twoTwoSplit_nonempty_implies_twoCover`), 2- and 4-crossing splicing (`eightCut_twoCrossing_splice`, `eightCut_fourCrossing_splice`), complement transfer (`eightCut_complement_implies_other_side`), and unconditional model extraction `Sheehan.EightCutParity.eightCut_to_parity_model` (together with the conditional bridge `Sheehan.EightCutParity.eightCut_support_second_hamilton_of_unsat` modulo `IsEmpty Sheehan.EightCutParity.EightCutParityModel`, bundled in `Sheehan.eightCut_parity_reduction_headline`).
    6. **Unconditional Exponential Weak-Domination Obstructions** (`WeakDomination.lean`): abstract port-packing theorem (`Sheehan.WeakDomination.port_packing_no_weak_dom`), kernel-checked 8-vertex block & 7 distinct replacement covers (`variantRedBool_injective`, `ordinary_bool8_three_ports`, `modified_bool8_one_port`), explicit simple 4-regular family `weakObsGraph` on `40 * k` vertices (`weakObsGraph_isFourRegular`), and `7 ^ k` distinct Hamilton cycles all defeating `IsWeakBlueDomSet` (`obsCycleEdges_isHamilton`, `obsCycleEdges_injective`, `obsCycleEdges_no_weak_dom`, `exists_exp_weak_dom_obstructions`, bundled in `Sheehan.weakDomination_exponential_headline`).
    7. **Preserved pre-existing PR #149 finite certificates** (`lean/Mathproofs/Combinatorics/SheehanOddGuardModule.lean`, `SheehanBothFixedMatchings.lean`): `SheehanOddGuardModule.module_certificate`, `no_nonempty_local_guard`, `SheehanBothFixedMatchings.fixed_matchings_certificate`, and `alternate_certificate`.
  - **Exact gaps remaining outside Lean 4 (why verdict is `PARTIAL`, not `PASS`):**
    1. **`IsEmpty Sheehan.EightCutParity.EightCutParityModel`** (`sheehan-eight-support.md`): the finite parity refutation is discharged externally in the dossier via a 3,770-variable / 12,694-clause CNF and a 737,806-step CaDiCaL binary LRAT proof; not executed per safety rules and not internalized as a Lean kernel proof. `eightCut_support_second_hamilton_of_unsat` carries `IsEmpty EightCutParityModel` explicitly as a hypothesis.
    2. **Short-side eight-cut census for shore length `n ≤ 12`** (`sheehan-eight-short-side.md`): 4,521,361 dihedral orbits of spanning red 4-path forests across `4 ≤ n ≤ 12` (including 4,182,205 orbits at `n = 12`) checked externally via Python/C++ scripts in the dossier remain outside Lean.
    3. **Secondary dossier items & connectivity/packing supplements:** 4-vertex-connectivity proofs for `weakObsGraph` and the 22-vertex `SheehanBothFixedMatchings` graph, the greedy `⌈m/17⌉` packing bound on arbitrary 4-edge-connected skeletons, the `n ≤ 10` four-cut arm census, nonaligned same-blue repeated-port cases, Harris degree-16 load bounds, and auxiliary fixtures among the 145 Markdown notes, 88 standalone dossier `.lean` sketches, and 200 script files in `research/reports/2026-11-29-sheehan-three-cut/` remain outside Lean.
    4. **Open conjectures:** Sheehan's conjecture and the unrestricted eight-cut two-cycle case remain open.
- **Scoped Lean Size & Axioms:** **12 files, 14,872 lines** (`10` new files under `lean/MathProofs/Sheehan/` totaling `14,756` lines + `2` preserved files totaling `116` lines). Exhaustive `Lean.collectAxioms` across all **2,243 declarations** (`2,211` in `Sheehan.*`, `32` in `SheehanOddGuardModule.*` + `SheehanBothFixedMatchings.*`) reports **0 non-standard axioms** (subsets of `[propext, Classical.choice, Quot.sound]` only), **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 `decide +kernel`**, and **0 `set_option`** overrides anywhere under `lean/MathProofs/Sheehan/`.
- **Preprint & PDF:**
  - `preprints/sheehan-hamilton-switching-cuts/paper.tex`: **626 lines, 35,858 bytes**, pure ASCII (`0` non-ASCII characters), **154/154 `\lean{...}` references** (`120` unique declarations, `0` missing), SHA-256 `ce8964d87fc692f30578a1fdd013ea2cc57c081cadbda8a64855414980f5f552`.
  - `preprints/sheehan-hamilton-switching-cuts/paper.pdf`: freshly compiled via 3-pass `pdflatex` in `alexgshaw/overfull-hbox:20251031` — **9 pages**, 0 errors, 0 warnings, 0 overfull hboxes, 100% embedded Type 1 fonts (`pdffonts`), visually inspected page-by-page (`pdftoppm -png -r 150`), SHA-256 `efe0e4191f50fae1a365ffaa4659abfdc2783b86b7f36452eb3c7230c5aad226`.
- **Safety & Dossier Integrity:** Per the SAFETY ADDENDUM, zero `.py`/`.js`/`.mjs`/`.cjs`/`.sh`/`.cpp` files under `research/` were executed or compiled, and every git command ran with `-c core.hooksPath=/dev/null`. Both the research dossier and the two pre-existing PR #149 Lean modules are byte-for-byte unmodified (`exit 0`).

## Exact Written Claims vs. Original PR Lean vs. New Repo Lean vs. Gaps

| Written claim (PR #149 dossier) | Original PR #149 repo Lean (`lean/Mathproofs/Combinatorics/`) | New repo Lean (`lean/MathProofs/Sheehan/`) | Remaining gap outside Lean |
|---|---|---|---|
| Berman Thm 5 & Thomason 1978 4-regular loopless multigraph parities (cited throughout dossier) | Not formalized | **Proved unconditionally:** `berman_even_spanningTree_decomps`, `thomason_even_diff_ordered`, `thomason_even_diff`, `thomason_even_vertexSplit`, `thomason_even_total`, `thomason_even_same`, `exists_second_hamDecomp`, `thomason_fourRegular_parity_headline` | None |
| Six-cut two-cycle dichotomy: another all-6 Hamilton cycle or `≥ 9` distinct 2-cut Hamilton cycles, coincident ports allowed (`sheehan-six-red-cut-two-blue.md`) | Not in `lean/` (dossier had finite table sketch only) | **Proved unconditionally on arbitrary `SimpleGraph V`:** `all_128_support_eq_12`, `any_ref_support_card_ge_twelve`, `sixCut_odd_A_implies_path_support`, `sixCut_twoCycle_second_hamilton`, `sixCut_twoCycle_exists_second`, `sixCut_twoCycle_headline` | None (sharpness fixtures on `n = 6, 12` remain dossier scripts) |
| Four-cut marked-edge switching: mark-free side, `(1, 1, 1)` three-mark, aligned `(2, 1)`, coincident-port `(2, 1)` (`sheehan-four-cut-*.md`) | Not in `lean/` (dossier had finite mod-2 sketches only) | **Proved unconditionally on arbitrary `SimpleGraph V`, arbitrary arm sizes, coincident ports allowed:** `singleMark_parity_eq`, `doubleMark_parity_eq`, `fourCut_markFreeSide_second_hamilton`, `fourCut_one_one_cut_second_hamilton`, `fourCut_aligned_two_one_second_hamilton`, `fourCut_repeated_ports_two_one_second_hamilton`, `fourCut_unconditional_headline` | `n ≤ 10` arm census and nonaligned same-blue repeated-port partial cases |
| Eight-cut alternating-rectangle switching, signed cycles, interlacing, order correlation, complete 6-pair, exact disjoint-pool ear lemma, unbounded `2k + 15` odd-shore family (`sheehan-eight-alternating-rectangles.md`) | Not in `lean/` (dossier had reduced orientation check only) | **Proved unconditionally on arbitrary `SimpleGraph V`:** `single_switch_iff`, `signed_cycle_second_hamilton`, `opposite_sign_pair_second_hamilton`, `double_switch_interlacing_hamilton`, `double_switch_interlacing_second_hamilton`, `same_pair_order_correlation_second_hamilton`, `complete_six_pairs_second_hamilton`, `disjoint_pool_switch_iff`, `oddShore_blue_disjoint_red`, `oddShore_realization_second_hamilton`, `eightCut_rectangles_pool_headline` | 60 finite literal graph replays in dossier |
| Eight-cut support theorem: if either side's singleton support graph or complement lacks a perfect matching, a 2-, 4-, or 8-crossing second Hamilton cycle exists (`sheehan-eight-support.md`) | Not in `lean/` (dossier had external CaDiCaL LRAT + scalar identity check) | **Graph-to-parity reduction proved unconditionally:** `exists_perm_canonical_fin8`, `all4Decomps_odd_iff_closureParity8`, `eightCut_split_parity_pair`, `eightCut_split_parity_sum_s`, `singletonSplit_nonempty_implies_support`, `twoTwoSplit_nonempty_implies_twoCover`, `eightCut_twoCrossing_splice`, `eightCut_fourCrossing_splice`, `eightCut_complement_implies_other_side`, `eightCut_to_parity_model`; **conditional bridge:** `eightCut_support_second_hamilton_of_unsat` / `eightCut_parity_reduction_headline` | **`IsEmpty EightCutParityModel`** (3,770-var / 12,694-clause CNF, 737,806-step CaDiCaL LRAT refutation outside Lean kernel) |
| Eight-cut short-side theorem for shore length `n ≤ 12` (`sheehan-eight-short-side.md`) | Not in `lean/` | Split-parity laws and 2/4-splicing infrastructure formalized in `EightCutParity.lean` | **4,521,361-orbit census** for `4 ≤ n ≤ 12` (`4,182,205` orbits at `n = 12`) via external Python/C++ scripts |
| Exponential weak-domination obstructions: `40k`-vertex simple 4-regular graph with `7^k` Hamilton cycles failing weak blue domination (`MANY-HAMILTON-WEAK-OBSTRUCTIONS.md`) | Not in `lean/` (dossier checked 8-vertex block only) | **Proved unconditionally end-to-end:** `port_packing_no_weak_dom`, `variantRedBool_injective`, `ordinary_bool8_three_ports`, `modified_bool8_one_port`, `weakObsGraph_isFourRegular`, `obsCycleEdges_isHamilton`, `obsCycleEdges_injective`, `obsCycleEdges_no_weak_dom`, `exists_exp_weak_dom_obstructions`, `weakDomination_exponential_headline` | 4-vertex-connectivity of `weakObsGraph`; greedy `⌈m/17⌉` packing on arbitrary 4-edge-connected skeletons |
| 9-vertex odd guard module & 22-vertex both-fixed-matchings locked fixtures (`BOTH-FIXED-MATCHINGS-LOCKED.md`, etc.) | `SheehanOddGuardModule.lean` (49 lines), `SheehanBothFixedMatchings.lean` (67 lines) | **Preserved unmodified and re-verified at Lean 4.35.0** (`leanchecker` + exhaustive axiom sweep) | 4-vertex-connectivity and full 5,051-cycle enumeration of the 22-vertex fixture; secondary exploratory dossier notes |

## Environment, Disk Guard, Dossier Integrity & Commit Lineage

- **Host:** `dominic` (Linux x86_64; `/` **117 GiB** free ≥ 100 GiB floor; `/mnt/HC_Volume_107098187` **537 GiB** free).
- **Toolchain:** `leanprover/lean4:v4.35.0` (`/root/projects/math/scratch/verify-138-cache/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean` and `leanchecker`).
- **Mathlib pin:** `56a005855ea17e0b0958f73ec801ae140b0a1679` (`lean/lakefile.lean`).
- **Dossier & legacy Lean immutability:**
  ```text
  $ git -c core.hooksPath=/dev/null diff --quiet 7d980fd74 HEAD -- research/reports/2026-11-29-sheehan-three-cut
  DOSSIER_UNMODIFIED_EXIT=0

  $ git -c core.hooksPath=/dev/null diff --quiet 7d980fd74 HEAD -- lean/Mathproofs/Combinatorics/SheehanOddGuardModule.lean lean/Mathproofs/Combinatorics/SheehanBothFixedMatchings.lean
  LEGACY_LEAN_UNMODIFIED_EXIT=0
  ```
- **First-parent commit lineage on `research/sheehan-marked-three-cut`:**
  - `7d980fd74` — Original PR #149 base commit
  - `cb327c67c` — Union-merge `origin/master` (`26614aa2e`, PR #296) into PR #149 branch
  - `544097daf` — `Multigraph.lean`, `Thomason.lean`
  - `b78a3ce6e` — `PortCut.lean`, `SixCut.lean`
  - `f527d3f44` — `FourCutSwitching.lean`
  - `92d46e7e5` — `EightCutRectangles.lean`
  - `6c325b68d` — `EightCutParity.lean`
  - `0200911bd` — `WeakDomination.lean`
  - `bc418beec` — `Main.lean`, `Sheehan.lean`, `lean/Mathproofs.lean`
  - `42bc129e4` — `lean/docs/sheehan-hamilton-switching-cuts.md`, `preprints/sheehan-hamilton-switching-cuts/{paper.tex, paper.pdf, README.md}`, `CONTENTS.md` (clean-archive certified head; `Lean Action CI` run `49137800237`: `success`)

## 1. Clean-Archive Fresh Build (`--trust=0 -DwarningAsError=true`)

Exported from `git -c core.hooksPath=/dev/null archive 42bc129e4228b68b89ebf950c3ecf53a26df3637` into an empty tree (`/root/projects/math/scratch/verify-149-cache/cert/tree`) and compiled sequentially into an empty build directory (`/root/projects/math/scratch/verify-149-cache/cert/build`) via `lean --trust=0 -DwarningAsError=true -R <tree>/lean` (**0 errors, 0 warnings, 82.09s total**):

| # | Module | Lines | Exit | Wall Time |
|---:|---|---:|---:|---:|
| 1 | `MathProofs.Sheehan.Multigraph` | 955 | 0 | 1.87s |
| 2 | `MathProofs.Sheehan.Thomason` | 1,754 | 0 | 5.12s |
| 3 | `MathProofs.Sheehan.PortCut` | 1,851 | 0 | 4.02s |
| 4 | `MathProofs.Sheehan.SixCut` | 1,587 | 0 | 8.28s |
| 5 | `MathProofs.Sheehan.FourCutSwitching` | 2,481 | 0 | 8.93s |
| 6 | `MathProofs.Sheehan.EightCutRectangles` | 2,546 | 0 | 25.47s |
| 7 | `MathProofs.Sheehan.EightCutParity` | 2,048 | 0 | 6.73s |
| 8 | `MathProofs.Sheehan.WeakDomination` | 1,340 | 0 | 6.13s |
| 9 | `MathProofs.Sheehan.Main` | 185 | 0 | 1.32s |
| 10 | `MathProofs.Sheehan` | 9 | 0 | 1.07s |
| 11 | `Mathproofs.Combinatorics.SheehanOddGuardModule` | 49 | 0 | 6.07s |
| 12 | `Mathproofs.Combinatorics.SheehanBothFixedMatchings` | 67 | 0 | 7.08s |
| | **Total (12 scoped files)** | **14,872** | **0** | **82.09s** |

## 2. Verbatim `#print axioms`, Non-Vacuity Probes & Exhaustive Namespace Sweep

Executed against the freshly compiled clean-archive `.olean` artifacts (`lean --trust=0 SweepAndProbe149.lean`, `SWEEP_EXIT=0`, `TIME=6.58s`):

### Verbatim `#print axioms` on all 58 headline theorems

```text
'Sheehan.Multigraph.berman_even_spanningTree_decomps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.Multigraph.thomason_even_diff_ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.Multigraph.thomason_even_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.Multigraph.thomason_even_vertexSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.Multigraph.thomason_even_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.Multigraph.thomason_even_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.Multigraph.exists_second_hamDecomp_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.Multigraph.exists_second_hamDecomp_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.Multigraph.exists_second_hamDecomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.SixCutTable.canonical_support_card_ge_twelve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.SixCutTable.any_ref_support_card_ge_twelve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.sixCut_odd_A_implies_path_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.sixCut_twoCycle_second_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.sixCut_twoCycle_exists_second' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.FourCut.fourCut_markFreeSide_second_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.FourCut.fourCut_one_one_cut_second_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.FourCut.fourCut_aligned_two_one_second_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.FourCut.fourCut_repeated_ports_two_one_second_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutRectangles.single_switch_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutRectangles.signed_cycle_second_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutRectangles.opposite_sign_pair_second_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutRectangles.double_switch_interlacing_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutRectangles.double_switch_interlacing_second_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutRectangles.same_pair_order_correlation_second_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutRectangles.complete_six_pairs_second_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutRectangles.disjoint_pool_switch_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutRectangles.oddShore_blue_disjoint_red' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutRectangles.oddShore_realization_second_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutParity.exists_perm_canonical_fin8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutParity.all4Decomps_odd_iff_closureParity8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutParity.eightCut_split_parity_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutParity.eightCut_split_parity_sum_s' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutParity.singletonSplit_nonempty_implies_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutParity.twoTwoSplit_nonempty_implies_twoCover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutParity.eightCut_twoCrossing_splice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutParity.eightCut_fourCrossing_splice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutParity.eightCut_complement_implies_other_side' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutParity.eightCut_to_parity_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutParity.eightCut_support_second_hamilton_of_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.WeakDomination.port_packing_no_weak_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.WeakDomination.variantRedBool_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.WeakDomination.ordinary_bool8_three_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.WeakDomination.modified_bool8_one_port' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.WeakDomination.weakObsGraph_isFourRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.WeakDomination.obsCycleEdges_isHamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.WeakDomination.obsCycleEdges_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.WeakDomination.obsCycleEdges_no_weak_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.WeakDomination.exists_exp_weak_dom_obstructions' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.thomason_fourRegular_parity_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.sixCut_twoCycle_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.fourCut_unconditional_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.eightCut_rectangles_pool_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.eightCut_parity_reduction_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.weakDomination_exponential_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'SheehanOddGuardModule.module_certificate' depends on axioms: [propext]
'SheehanOddGuardModule.no_nonempty_local_guard' depends on axioms: [propext, Quot.sound]
'SheehanBothFixedMatchings.fixed_matchings_certificate' does not depend on any axioms
'SheehanBothFixedMatchings.alternate_certificate' does not depend on any axioms
```

### Exhaustive `Lean.collectAxioms` sweep across all scoped namespaces

```text
EXHAUSTIVE_AXIOMS checked=2243 sheehan=2211 legacy=32 non_standard=0
SWEEP_EXIT=0 TIME=6.58s
```

Non-vacuity concrete probes (`weakDomination_exponential_headline 1` producing an explicit 40-vertex simple 4-regular graph with 7 distinct weak-domination-failing Hamilton cycles; `oddShoreOrder 0 = 15`, `oddShoreOrder 1 = 17`) all typechecked cleanly in the same run (`EXIT=0`).

## 3. Independent Pinned 1-Core `leanchecker` Replay

Command template: `taskset -c 15 nice -n 10 /root/projects/math/scratch/verify-138-cache/elan/toolchains/leanprover--lean4---v4.35.0/bin/leanchecker <Module>` with `LEAN_PATH` rooted at `/root/projects/math/scratch/verify-149-cache/cert/build`.

### Nonexistent-module control

```text
$ taskset -c 15 nice -n 10 $CHECKER_BIN MathProofs.Sheehan.DoesNotExist
CONTROL_EXIT=1
uncaught exception: Could not find any oleans for: MathProofs.Sheehan.DoesNotExist
```

### All 12 scoped modules (`EXIT=0`, `143.22s` total)

| # | Module | Exit | Wall Time |
|---:|---|---:|---:|
| 1 | `MathProofs.Sheehan.Multigraph` | 0 | 6.58s |
| 2 | `MathProofs.Sheehan.Thomason` | 0 | 6.93s |
| 3 | `MathProofs.Sheehan.PortCut` | 0 | 6.68s |
| 4 | `MathProofs.Sheehan.SixCut` | 0 | 9.58s |
| 5 | `MathProofs.Sheehan.FourCutSwitching` | 0 | 7.43s |
| 6 | `MathProofs.Sheehan.EightCutRectangles` | 0 | 12.64s |
| 7 | `MathProofs.Sheehan.EightCutParity` | 0 | 7.33s |
| 8 | `MathProofs.Sheehan.WeakDomination` | 0 | 9.43s |
| 9 | `MathProofs.Sheehan.Main` | 0 | 6.42s |
| 10 | `MathProofs.Sheehan` | 0 | 49.45s |
| 11 | `Mathproofs.Combinatorics.SheehanOddGuardModule` | 0 | 9.78s |
| 12 | `Mathproofs.Combinatorics.SheehanBothFixedMatchings` | 0 | 10.99s |
| | **Total (12 modules)** | **0** | **143.22s** |

## 4. Source Hygiene Scan (All 12 Scoped Lean Files)

```text
[sorry]         0 code hits (1 docstring mention in Multigraph.lean:14)
[admit]         0
[axiom]         0
[native_decide] 0 code hits (1 docstring mention in Multigraph.lean:14)
[decide_kernel] 0
[unsafe]        0
[implemented_by] 0
[extern]        0
[set_option]    0 in lean/MathProofs/Sheehan/** (4 pre-existing lines in SheehanOddGuardModule.lean:31-32 and SheehanBothFixedMatchings.lean:41-42)
```

## 5. Preprint & PDF Verification

- **ASCII & identifier check on `preprints/sheehan-hamilton-switching-cuts/paper.tex`:**
  ```text
  ASCII_CHECK non_ascii=0
  LEAN_REFS total=154 unique=120 missing=0
  lines=626 bytes=35858
  sha256=ce8964d87fc692f30578a1fdd013ea2cc57c081cadbda8a64855414980f5f552
  ```
- **3-pass Docker `pdflatex` build (`alexgshaw/overfull-hbox:20251031`):**
  ```text
  PASS_1_EXIT=0  PASS_2_EXIT=0  PASS_3_EXIT=0
  WARNINGS / OVERFULL / ERROR (PASS 3): NONE
  Pages: 9 (612 x 792 pts, PDF 1.5)
  Fonts: 20/20 Type 1 embedded subset with Unicode ToUnicode maps (pdffonts)
  Visual check: all 9 pages rendered via pdftoppm -png -r 150 and inspected
  sha256=efe0e4191f50fae1a365ffaa4659abfdc2783b86b7f36452eb3c7230c5aad226
  ```

## 6. GitHub Actions `Lean Action CI` Confirmation

- Run ID **`49137800237`** (job **`151155494058`**, event `push`, head `42bc129e4228b68b89ebf950c3ecf53a26df3637`): **`completed` / `success`** (`Build completed successfully (19774 jobs)` in `4m6s`, including all 10 `MathProofs.Sheehan.*` modules and the full `mathproofs` repository target).
- The subsequent receipt-only commit adds `VERIFY-149.md` without modifying any `.lean` or `.tex` source.
