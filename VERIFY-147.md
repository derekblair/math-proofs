# Verification Receipt — PR #147 (`research/frankl-height-six-restrictions`)

## Summary Verdict (Tranche 2 — `math-formalize-147`)

- **Lean & Mathematical Bar:** **PASS (Unconditional)** — All three remaining written gaps of PR #147 (`frankl-23000-high-mass.md`, `frankl-23000-cutoff.md` / `frankl-24000-cutoff.md` / `frankl-990k-cutoff.md` / `frankl-plane-cap-64m.md`, and projected quartic/cubic cell certificates) are now **completely formalized and kernel-checked unconditionally** alongside Tranche 1's structural restrictions and sharp cubic star-moment theorem: **18 Lean files (17 submodules + umbrella, 17,536 lines)** under `lean/MathProofs/FranklHeightSixRestrictions/` wired into `lean/Mathproofs.lean`, freshly compiled from an empty output directory with `-DwarningAsError=true` at exact repo pin (`leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`), independently replayed per-module and `--fresh` by `leanchecker`:
  1. **Unconditional 23,000 ground-label cutoff & bilateral PR #138 + PR #147 headline (`ProjectedGeometry`, `ProjectedCertificates`, `Main`):** `frankl_height_six_restrictions_cutoff_headline` (`12 ≤ n < 23,000` and `4n + 10 ≤ |F|`), `ProjectedCertificates.isMinimum_ground_lt_23000` (re-exported as `isMinimum_ground_lt_23000`), plus immediate corollaries `< 24,000`, `< 26,000`, `< 35,000`, `< 50,000`, `< 80,000`, `< 990,000`, and `< 64,000,000`.
  2. **Pure Lean-kernel `decide` projected quartic/cubic certificates (`ProjectedGeometry`, `ProjectedCertificates`):** projected rank-3 quotient construction (`projected_quotient_of_long_line`), Bonferroni line-count ceilings (`lines_card_lt_of_bonferroni`), analytic `quartic_cell_contradiction`, `cubic_cell_contradiction`, `tiny_cubic_contradiction`, GCD-free integer-fraction arithmetic (`PFrac`), sound Boolean cell checker (`checkQuarticCell_sound`, `quartic_cells_eliminate`), and pure kernel `decide` verification (zero `native_decide`) of all **11 adaptive quartic cells (155 checked `q`-steps)** across `(T, K) ∈ {(12, 0.02607), (15.9, 0.02925), (19, 0.02952)}` (`lowCells_verified`, `midCells_verified`, `highCells_verified`), closing `regime_low_impossible`, `regime_mid_impossible`, and `regime_high_impossible`.
  3. **Unconditional high-mass bridge `|F| ≤ 38n` (`t ≤ 19n`) for `n ≥ 23,000` (`MinimumPointSystem`, `HighMassLines`, `HighMassLowCover`, `HighMassCoplanar`):** `HighMassCoplanar.isMinimum_high_mass_bound` (re-exported as `isMinimum_high_mass_bound`, proved strictly upstream of `ProjectedGeometry` and `ProjectedCertificates`), via Sauer–Shelah fiber bounds, greedy rank-≤3 closure, `isMinimum_long_line_singletons`, retained-plane tuple injections, 4-stage seeded near-cover (`high_mass_near_cover_lines`, `< 2,435` uncovered labels), one-line `0.865n` cap (`one_line_cap_865`), two-noncoplanar exclusion (`two_noncoplanar_excluded`), and coplanar 2/3/4-line exclusions (`two_coplanar_excluded_8841`, `three_coplanar_all_large_excluded`, `four_coplanar_excluded`).
  4. **Tranche 1 structural restrictions, strong plane occupancy caps, ambient third-intersection long lines, and sharp three-term cubic star-moment theorem (`VCHeight`, `Normalized`, `UniversalPlane`, `ThreePairPlanes`, `PointWitness`, `LinearPropagation`, `PlaneOccupancyCap`, `AmbientThirdIntersection`, `StarMoment`, `ProjectivePlaneSharpness`):** preserved intact with backward-compatible `frankl_height_six_restrictions_isMinimum_headline` and `frankl_height_six_restrictions_star_moment_headline`.
- **Overall Bar Verdict:** **PASS** — Every Lean theorem and dossier gap (`(a)` high-mass bridge `t ≤ 19n`, `(b)` finite ground-label cutoffs `n < 64M` down to `n < 23,000`, and `(c)` pure kernel `decide` projected quartic/cubic cell certificates) is unconditionally proved at repo pin with standard axioms only, zero `sorry`/`admit`/`native_decide`, fresh build `-DwarningAsError=true`, `leanchecker --fresh` PASS, green GitHub Actions `Lean Action CI` (`49130785797`, `49130790112`, `49130787844`), and matching compiled 11-page `paper.pdf` (`406,281` bytes, SHA-256 `369db1ea62ebd003f90e8777ed6565dda174434408c5524c984b4b4c8e41c62a`) built on TinyTeX from extended Tranche-2 `paper.tex` (**708 lines, 41,344 bytes**, SHA-256 `2a4627c3b3fcaef5067def8317c76099299e1a2bbeb4245bc07b5be93df50f87`, **150/150** unique `\lean{...}` declarations verified).
- **Axioms & Kernel Trust:** Exhaustive `Lean.collectAxioms` sweep across all **18 files (`481` non-internal declarations, `1,482` total constants under `FranklHeightSixRestrictions.*`)** reports **0 nonstandard axioms** (`distinct_axioms = [propext, Classical.choice, Quot.sound]`), **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 `decide +kernel`**, and **0 `set_option`** overrides.
- **Safety Addendum Compliance:** Every `.py` and `.js` file under `research/reports/2026-11-29-frankl-height-six/` was treated strictly as data (read/audited as text only, **never executed, compiled, or run**). Every git command in the worktree passed `-c core.hooksPath=/dev/null`.
- **Preserved Research Dossier:** Byte-for-byte unmodified relative to PR #147 initial draft head `86d09bd54104665d7914d00117c6fa4211b811cb` (`git diff --quiet 86d09bd54 HEAD -- research/reports/2026-11-29-frankl-height-six` exit `0`).
- **Remaining Open Range (outside both Lean and dossier claims):** Every `FranklHeightSix.IsMinimum 6 F` satisfies `12 ≤ n < 23,000` and `|F| ≥ 4n + 10`; the remaining finite range `12 ≤ n < 23,000` has not been searched and height six remains open.

## Exact Written Claims of PR #147 vs. Original Lean vs. New Repo Lean

| Written claim (PR #147 dossier `research/reports/2026-11-29-frankl-height-six/`) | Relation to PR #138 (`FranklHeightSix`) | Original PR #147 Lean (`@ 86d09bd54`) | New repo Lean (`lean/MathProofs/FranklHeightSixRestrictions/`) | Status |
|---|---|---|---|---|
| Union-closed Sauer–Shelah height bound `\|F\| ≤ ∑_{i<h} C(n, i)` | Upper bound complementing PR #138 lower bound `\|F\| ≥ 4n + 10` | Standalone `.lean` (`frankl-vc-height-sauer-shelah.lean`) | **Proved unconditionally:** `VCHeight.lean` (`card_bound_on_ground`, `counterexample_card_le_sauer_shelah`) | Complete |
| Universal rank-3 plane cap `10 g(P) ≤ 3\|F\| + 22n` + 6-line exterior cover | Upper-side structural constraint | Standalone `.lean` (`...-universal-plane-full.lean`) | **Proved unconditionally:** `UniversalPlane.lean` (`universal_rank_three_plane_cap`, `six_rank_two_exterior_cover`, `counterexample_universal_rank_three_plane_cap`) | Complete |
| No-cutoff 3-distinct-pair-planes union bound | Structural constraint | Standalone `.lean` (`...-three-pair-distinct-no-cutoff-full.lean`) | **Proved unconditionally:** `ThreePairPlanes.lean` (`three_distinct_pair_planes_no_cutoff`) | Complete |
| Minimal deletion dichotomy, point-witness transfer, two-layer upper-fiber excess | Structural constraint | Standalone `.lean` (`...-finite-reduction-point-witness.lean`, `...-upper-fiber-excess.lean`) | **Proved unconditionally:** `PointWitness.lean` (`minimal_deletion_dichotomy`, `pointSystem_of_minimal`, `card_mul_le_residual_of_two_layers`) | Complete |
| Conditional `40n` linear family-size propagation (`n ≥ 1.8M` and `n ≥ 749,620`) | Conditional upper bound | Standalone `.lean` (`...-linear-20-propagation.lean`) | **Proved (explicitly conditional):** `LinearPropagation.lean` (`conditional_linear_family_bound`, `conditional_sharper_linear_family_bound`) | Complete as conditional theorem |
| Strong rank-3 plane occupancy caps `g + ℓ ≤ t`, `< 0.70t`, `< 0.691t`, `< 0.69t` (`frankl-plane-cap-64m.md`, `frankl-990k-cutoff.md`, `frankl-23000-cutoff.md`) | Upper-side occupancy cap | Written prose + scalar `norm_num` stub only | **Proved unconditionally:** `PlaneOccupancyCap.lean` (Steps 1–3 + direct `IsMinimum 6 F` corollaries) | Complete |
| Ambient third-intersection large low-rank sets (`> 0.113n`, `0.1242n`, `0.12477n`) & long rank-2 lines (`> 0.02607n`, `0.02925n`, `0.02952n`) at `n ≥ 23,000` (`frankl-ambient-third-intersection.md`, `frankl-23000-cutoff.md`) | Combines with PR #138 `IsMinimum.separating` + `headline` | 58-line scalar `norm_num` stub (`Frankl23000Ambient.lean`) + prose | **Proved unconditionally:** `AmbientThirdIntersection.lean` (all 3 regimes + direct `IsMinimum 6 F` long-line theorems) | Complete |
| Sharp three-term cubic star-moment asymptotics (`1/4, 3/2, -4`) + `PG(2, q)` sharpness (`frankl-rank-star-moment.md`, HEAD `86d09bd54`) | Independent incidence theorem motivated by rank-4 stars | 71-line scalar identities only (`FranklStarMomentScalar.lean`) + prose + Python script | **Proved unconditionally:** `StarMoment.lean` + `ProjectivePlaneSharpness.lean` (finite bounds, constructive `-4` upper envelope, literal `InterClosed` `PG(2, q)` construction & prime sharpness) | Complete |
| **(a) High-mass bridge `t ≤ 19n` (`\|F\| ≤ 38n`) for `n ≥ 23,000`** (`frankl-23000-high-mass.md`) | Combines with PR #138 `IsMinimum` + `PlaneOccupancyCap` | Written prose + unexecuted `.js` replay | **NEW Tranche-2 proved unconditionally (strictly upstream of projected certs):** `MinimumPointSystem.lean`, `HighMassLines.lean`, `HighMassLowCover.lean`, `HighMassCoplanar.lean` (`HighMassCoplanar.isMinimum_high_mass_bound`) | Complete |
| **(b) Finite ground-label cutoffs `n < 64M` down to `n < 23,000`** (`frankl-plane-cap-64m.md`, `frankl-990k-cutoff.md`, `frankl-24000-cutoff.md`, `frankl-23000-cutoff.md`) | Bilateral framing `12 ≤ n < 23,000`, `\|F\| ≥ 4n + 10` with PR #138 | Written prose + unexecuted `.py`/`.js` scripts | **NEW Tranche-2 proved unconditionally:** `ProjectedCertificates.isMinimum_ground_lt_23000`, `frankl_height_six_restrictions_cutoff_headline`, and corollaries `< 24k`..`< 64M` | Complete |
| **(c) Projected quartic/cubic cell certificates across all 3 `(T, K)` regimes** (`frankl-23000-cutoff.md`, `frankl-24000-cutoff.md`) | Combines `AmbientThirdIntersection` + `HighMassCoplanar` | Written prose + unexecuted `.py`/`.js` scripts | **NEW Tranche-2 proved unconditionally (pure kernel `decide`, zero `native_decide`):** `ProjectedGeometry.lean` + `ProjectedCertificates.lean` (GCD-free `PFrac`, 11 adaptive quartic cells = 155 `q`-steps + analytic cubic & tiny-cubic cells) | Complete |

## Environment, TeX Audit, and Commit Lineage

- **Host:** `dominic` (Linux x86_64; disk guard satisfied throughout: `/` `117 GiB` free ≥ `100 GiB` hard floor; `/mnt/HC_Volume_107098187` workshop volume `536 GiB` free; all caches/builds on `/root/projects/math/scratch/verify-147-cache`).
- **Toolchain:** `leanprover/lean4:v4.35.0` — `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
- **Mathlib pin:** `56a005855ea17e0b0958f73ec801ae140b0a1679` (`git diff --quiet origin/master HEAD -- lean/MathProofs/FranklHeightSix lean/lean-toolchain lean/lake-manifest.json lean/lakefile.toml` exit `0`).
- **TeX availability on `dominic`:** Only `texlive-base` / `texlive-binaries` (`tex`, `pdftex`, `etex`, `luatex`, `xetex`); `pdflatex`, `xelatex`, `lualatex`, `tectonic`, `latexmk`, and `article.cls` are absent; fresh software installation is prohibited by fleet standing rules.
- **Commit lineage on `research/frankl-height-six-restrictions` (mirrored to `lane/math-verify-147-wip-20261213`):**
  - `86d09bd54` — Original PR #147 draft head (`Determine the sharp three-term expansion for fixed-rank cubic star moments`)
  - `d2b260005` — Merge `origin/master` (`c27af0180`, PR #145) into `research/frankl-height-six-restrictions`
  - `38be4781a` — Add `VCHeight`, `Normalized`, `UniversalPlane`, `ThreePairPlanes`, `PointWitness`, `LinearPropagation`
  - `53c1a2d78` — Formalize strong rank-three plane occupancy caps (`0.70t`, `0.691t`, `0.69t`)
  - `e506e0f2c` — Formalize ambient third-intersection bounds and unconditional long lines at `n ≥ 23,000`
  - `e9e5ac224` — Formalize sharp three-term cubic star-moment asymptotics and `PG(2, q)` sharpness
  - `61e780939` — Add `FranklHeightSixRestrictions` umbrella, docs, pure-ASCII preprint, and `CONTENTS.md` entry
  - `e144a0a86` — Union merge `origin/master` (`992c75ee9`, PR #144) into `research/frankl-height-six-restrictions`
  - `b891fe85f` — Add Tranche-1 `VERIFY-147.md` receipt (CI runs `49116295767` / `49116300915` PASS)
  - `01367c5fe` — Step 1: commit coordinator-built 10-page `paper.pdf` (`4c3f6974...`) and update `VERIFY-147.md`, `README.md`, `CONTENTS.md` (CI run `49121424281` PASS)
  - `c17b0cf90` — Add `MinimumPointSystem.lean` and `HighMassLines.lean` (4-stage high-mass bootstrap)
  - `e5e3aff69` — Add `HighMassLowCover.lean` (one-line `0.865n` cap and two-noncoplanar exclusion)
  - `f2a4447a0` — Add `HighMassCoplanar.lean` (coplanar 2/3/4-line exclusions and unconditional `|F| ≤ 38n` high-mass bound)
  - `b56769bf7` — Add `ProjectedGeometry.lean` (projected quotient, Bonferroni ceilings, analytic quartic/cubic/tiny-cubic contradictions)
  - `bfe51731a` — Add `ProjectedCertificates.lean` (GCD-free `PFrac` kernel `decide` certificates and unconditional `n < 23,000` cutoff)
  - `440b3c21e` — Union merge `origin/master` (`26614aa2e`, PR #296) into `research/frankl-height-six-restrictions`
  - `aa322e855` — Wire all 18 modules into `Main.lean`, update `lean/docs/frankl-height-six-restrictions.md`, `CONTENTS.md`, `preprints/frankl-height-six-restrictions/README.md`, extended `paper.tex`, and Tranche-2 `VERIFY-147.md` receipt (`Lean Action CI` PASS: push `49130785797`, pull_request `49130790112`, WIP push `49130787844`)
  - Tranche-2 PDF commit — Commit coordinator-built 11-page Tranche-2 `preprints/frankl-height-six-restrictions/paper.pdf` (`406,281` bytes, SHA-256 `369db1ea62ebd003f90e8777ed6565dda174434408c5524c984b4b4c8e41c62a`) matching `paper.tex` (`2a4627c3...`) and update `VERIFY-147.md`, preprint `README.md`, `CONTENTS.md`, and Lean doc to final `PASS`

## 1. Tranche-2 Phase A — Fresh Build from Scratch (`-DwarningAsError=true`, All 18 Modules)

Compiled freshly into an empty output directory (`/root/projects/math/scratch/verify-147-cache/fresh147_t2`, with read-only symlinks only to the certified master `MathProofs/FranklHeightSix` `.olean`s) via:

```bash
nice -n 10 taskset -c 8-15 lean -DwarningAsError=true -R . -o "$FRESH/$rel.olean" -i "$FRESH/$rel.ilean" "$rel.lean"
```

Immutability gates (`exit 0`):

```text
dossier_diff_exit=0
pins_and_pr138_diff_exit=0
leanprover/lean4:v4.35.0
```

Every module exited `0` with **0 errors and 0 warnings** (total fresh wall time **128.00s**):

| # | Module | Lines | Exit | Wall Time |
|---:|---|---:|---:|---:|
| 1 | `MathProofs/FranklHeightSixRestrictions/VCHeight` | 152 | 0 | 1.18s |
| 2 | `MathProofs/FranklHeightSixRestrictions/Normalized` | 402 | 0 | 1.38s |
| 3 | `MathProofs/FranklHeightSixRestrictions/UniversalPlane` | 856 | 0 | 2.47s |
| 4 | `MathProofs/FranklHeightSixRestrictions/ThreePairPlanes` | 609 | 0 | 3.84s |
| 5 | `MathProofs/FranklHeightSixRestrictions/PointWitness` | 499 | 0 | 1.54s |
| 6 | `MathProofs/FranklHeightSixRestrictions/LinearPropagation` | 332 | 0 | 1.83s |
| 7 | `MathProofs/FranklHeightSixRestrictions/PlaneOccupancyCap` | 1,692 | 0 | 6.18s |
| 8 | `MathProofs/FranklHeightSixRestrictions/AmbientThirdIntersection` | 1,457 | 0 | 6.59s |
| 9 | `MathProofs/FranklHeightSixRestrictions/StarMoment` | 1,585 | 0 | 16.70s |
| 10 | `MathProofs/FranklHeightSixRestrictions/ProjectivePlaneSharpness` | 700 | 0 | 2.79s |
| 11 | `MathProofs/FranklHeightSixRestrictions/MinimumPointSystem` | 1,691 | 0 | 9.76s |
| 12 | `MathProofs/FranklHeightSixRestrictions/HighMassLines` | 1,687 | 0 | 18.61s |
| 13 | `MathProofs/FranklHeightSixRestrictions/HighMassLowCover` | 2,026 | 0 | 15.51s |
| 14 | `MathProofs/FranklHeightSixRestrictions/HighMassCoplanar` | 1,582 | 0 | 12.66s |
| 15 | `MathProofs/FranklHeightSixRestrictions/ProjectedGeometry` | 1,306 | 0 | 18.00s |
| 16 | `MathProofs/FranklHeightSixRestrictions/ProjectedCertificates` | 741 | 0 | 5.03s |
| 17 | `MathProofs/FranklHeightSixRestrictions/Main` | 218 | 0 | 1.80s |
| 18 | `MathProofs/FranklHeightSixRestrictions` | 1 | 0 | 1.69s |
| | **Total** | **17,536** | **0** | **128.00s** |

## 2. Tranche-2 Phase B — Static Scan, Exhaustive Axiom Audit, Negative Controls, Clash Check, and Preprint Audit

### 2.1 Static forbidden-construct scan (`exit 0`)

Scanned all 18 `.lean` files (after stripping comments) for `sorry`, `admit`, `native_decide`, `decide +kernel`, `axiom`, `opaque`, `implemented_by`, `@[extern`, `unsafe`, `set_option`, `#print axioms`, and `partial def`:

```text
Scanned 18 Lean files, hits=0
```

### 2.2 Exhaustive `Lean.collectAxioms` sweep (`exit 0`)

```text
COLLECT_AXIOMS_TOTAL=481 ALL_CONSTANTS=1482 NONSTANDARD=0
```

### 2.3 Well-typed custom-axiom negative control (`exit 1` as expected)

```text
CAUGHT_CUSTOM_AXIOM=bogusProof
/root/projects/math/scratch/verify-147-cache/tmp_t2/neg_axiom.lean:6:0: error: caught bogusProof
CUSTOM_AXIOM_NEG_CONTROL=PASS (exit=1)
```

### 2.4 Verbatim `#print axioms` on Tranche-2 and headline public theorems (`exit 0`)

```text
'FranklHeightSixRestrictions.frankl_height_six_restrictions_cutoff_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.isMinimum_ground_lt_23000' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.isMinimum_high_mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedCertificates.isMinimum_ground_lt_23000' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedCertificates.isMinimum_ground_lt_24000' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedCertificates.isMinimum_ground_lt_26000' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedCertificates.isMinimum_ground_lt_35000' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedCertificates.isMinimum_ground_lt_50000' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedCertificates.isMinimum_ground_lt_80000' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedCertificates.isMinimum_ground_lt_990000' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedCertificates.isMinimum_ground_lt_64000000' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedCertificates.regime_low_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedCertificates.regime_mid_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedCertificates.regime_high_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedCertificates.checkQuarticCell_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedGeometry.projected_quotient_of_long_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedGeometry.quartic_cell_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedGeometry.cubic_cell_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectedGeometry.tiny_cubic_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.HighMassCoplanar.isMinimum_high_mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.HighMassCoplanar.two_coplanar_excluded_8841' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.HighMassCoplanar.three_coplanar_all_large_excluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.HighMassCoplanar.four_coplanar_excluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.HighMassLowCover.one_line_cap_865' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.HighMassLowCover.two_noncoplanar_excluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.HighMassLines.high_mass_near_cover_lines' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.isMinimum_long_line_singletons' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.quotient_of_fixed_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.frankl_height_six_restrictions_isMinimum_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.frankl_height_six_restrictions_star_moment_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
```

*(All 31 Tranche-1 `#print axioms` declarations also verified in the exhaustive 481-declaration `Lean.collectAxioms` sweep above with `NONSTANDARD=0`.)*

### 2.5 Full `import Mathlib` open-namespace clash check (`exit 0`)

Importing `Mathlib` + `MathProofs.FranklHeightSixRestrictions` and opening all nine namespaces (`FranklHeightSixRestrictions`, `AmbientThirdIntersection`, `StarMoment`, `ProjectivePlaneSharpness`, `HighMassLines`, `HighMassLowCover`, `HighMassCoplanar`, `ProjectedGeometry`, `ProjectedCertificates`) simultaneously resolves `@frankl_height_six_restrictions_cutoff_headline`, `@frankl_height_six_restrictions_isMinimum_headline`, `@frankl_height_six_restrictions_star_moment_headline`, `@FranklHeightSixRestrictions.isMinimum_ground_lt_23000`, and `@FranklHeightSixRestrictions.isMinimum_high_mass_bound` with zero clashes (`MATHLIB_CLASH_CHECK=PASS`, exit `0`).

### 2.6 Preprint `paper.tex` static & declaration-cross-reference audit (`exit 0`)

```text
paper.tex bytes=41344 lines=708 sha256=2a4627c3b3fcaef5067def8317c76099299e1a2bbeb4245bc07b5be93df50f87 non_ascii=0
balanced_dollars=386 inline_lean_in_math=0 display_lean_in_math=0 align_lean_in_math=0
balanced_envs=26
total_unique_lean_refs=150 missing=0
```

Committed PDF status (`sha256sum` & `pdfinfo`):
- `preprints/frankl-height-six-restrictions/paper.pdf`: **PRESENT — 11 pages, 406,281 bytes**, SHA-256 `369db1ea62ebd003f90e8777ed6565dda174434408c5524c984b4b4c8e41c62a`, compiled on coordinator desk TinyTeX directly from Tranche-2 `paper.tex` (`2a4627c3b3fcaef5067def8317c76099299e1a2bbeb4245bc07b5be93df50f87`).

## 3. Tranche-2 Phase C — Independent `leanchecker` Kernel Replay (1 Core Pinned, All 18 Modules)

Executed against the fresh `.olean` directory (`/root/projects/math/scratch/verify-147-cache/fresh147_t2`) with `nice -n 10 taskset -c 9 leanchecker`:

```text
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.VCHeight                  5.50s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.Normalized                4.44s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.UniversalPlane            4.95s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.ThreePairPlanes           4.85s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.PointWitness              4.53s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.LinearPropagation         4.65s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.PlaneOccupancyCap         5.60s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.AmbientThirdIntersection   5.41s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.StarMoment                5.80s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.ProjectivePlaneSharpness   4.97s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.MinimumPointSystem        5.59s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.HighMassLines             6.11s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.HighMassLowCover          7.62s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.HighMassCoplanar          6.88s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.ProjectedGeometry         5.57s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.ProjectedCertificates     5.15s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.Main                      4.93s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions                          82.42s
LEANCHECKER PER-MODULE TOTAL (18 modules): 175.30s
LEANCHECKER --fresh OK MathProofs.FranklHeightSixRestrictions                 379.68s
```

Nonexistent-module negative control (`exit 1` as expected):

```text
$ nice -n 10 taskset -c 9 leanchecker MathProofs.FranklHeightSixRestrictions.NoSuchModule
uncaught exception: Could not find any oleans for: MathProofs.FranklHeightSixRestrictions.NoSuchModule
LEANCHECKER_NEG_CONTROL=PASS (exit=1)
```

## 4. Historical Tranche-1 Record (`01367c5fe` / `b891fe85f`)

- Tranche 1 verified the initial 12 modules (8,445 lines, 273 non-internal declarations, 0 nonstandard axioms, fresh build `53.79s`, `leanchecker --fresh` `411.78s`), committed coordinator-built 10-page `paper.pdf` (`4c3f6974...`) matching Tranche-1 `paper.tex` (`512ed40c...`, 642 lines, 90/90 `\lean{...}` refs), and passed GitHub Actions `Lean Action CI` (`49116295767`, `49116300915`, `49121424281`).
