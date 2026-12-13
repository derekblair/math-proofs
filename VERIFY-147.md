# Verification Receipt — PR #147 (`research/frankl-height-six-restrictions`)

## Summary Verdict

- **Overall Bar Verdict:** `PARTIAL` (Formalized Lean increment **PASS** unconditionally with standard axioms only, full `leanchecker --fresh` replay, and matching compiled 10-page `paper.pdf`; **one remaining scope gap** prevents full dossier `PASS`: the dossier's written finite ground-label cutoffs down to `n < 23,000`, high-mass bridge `t ≤ 19n`, and projected quartic/cubic cell certificates remain unformalized in Lean).
- **Lean & Mathematical Bar (Formalized Increment):** **PASS** — **12 new Lean modules (8,445 lines)** under `lean/MathProofs/FranklHeightSixRestrictions/` plus umbrella `lean/MathProofs/FranklHeightSixRestrictions.lean`, wired into `lean/Mathproofs.lean`, freshly compiled from scratch with `-DwarningAsError=true` at the exact repository pin (`leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`), independently replayed per-module and `--fresh` by `leanchecker`:
  1. **Sauer–Shelah VC height bound & PR #138 complement bridge (`VCHeight`, `Normalized`):** `card_bound_on_ground`, `card_bound`, `counterexample_card_le_sauer_shelah`, `InterClosed`, `occurs`, `pointOccurs`, `Normalized`, exact `chainRank` (`chainRank_le_properSubsets_card`), `complementFamily`, `normalized_complementFamily`, and `isMinimum_complement_params` (importing PR #138's `FranklHeightSix.headline` and `Counterexample.twelve_le_ground` directly without re-proving PR #138).
  2. **Ported structural & conditional Lean modules (`UniversalPlane`, `ThreePairPlanes`, `PointWitness`, `LinearPropagation`):** `universal_rank_three_plane_cap` (`10 g(P) ≤ 3|F| + 22n`), `six_rank_two_exterior_cover`, `counterexample_universal_rank_three_plane_cap`, `three_distinct_pair_planes_no_cutoff`, `minimal_deletion_dichotomy`, `pointSystem_of_minimal`, `dominated_point_transfer`, `card_mul_le_residual_of_two_layers`, and conditional `40n` linear propagation (`conditional_linear_family_bound` for `n ≥ 1,800,000`, `conditional_sharper_linear_family_bound` for `n ≥ 749,620`).
  3. **NEW paper-to-Lean strong rank-three plane occupancy caps (`PlaneOccupancyCap`):** full three-step combinatorial formalization of `frankl-plane-cap-64m.md` (`rank_three_u_le_t`: `g(P) + ℓ(P) ≤ t`; `rank_three_double_count`: exact block-hypergraph double count with slack `2 + 2d`, `d² ≤ 2g`; `rank_three_occupancy_cap_{70,691,69}`: `< 0.70t` for `t ≥ 45,999`, `< 0.691t` for `t ≥ 276,000`, `< 0.69t` for `t ≥ 365,700`) and direct `FranklHeightSix.IsMinimum 6 F` corollaries (`isMinimum_rank_three_occupancy_cap_{70,691,69}`).
  4. **NEW paper-to-Lean ambient third-intersection bounds & unconditional long rank-two lines at `n ≥ 23,000` (`AmbientThirdIntersection`):** `trace_marginal_bound`, `ordered_triple_inter_sum_ge`, `star_pair_sum_le`, `star_bonferroni_sum_le`, `star_cauchy_schwarz_sum`, `star_triple_prob_heavy_light`, `weighted_star_triple_bound`, `weighted_root_lt`, unconditional `exists_large_low_rank_{low,middle,high}` (`> 0.113n`, `> 0.1242n`, `> 0.12477n`), point-separation atomicity (`rank_one_card_le_one_of_separating` via `FranklHeightSix.IsMinimum.separating`), and direct unconditional long rank-two lines on `FranklHeightSix.IsMinimum 6 F` at `n ≥ 23,000`: `isMinimum_exists_long_line_low` (`> 0.02607n`), `isMinimum_exists_long_line_middle` (`> 0.02925n`, `t ≥ 12n`), and `isMinimum_exists_long_line_high` (`> 0.02952n`, `10t ≥ 159n`), bundled in `frankl_height_six_restrictions_isMinimum_headline`.
  5. **NEW complete paper-to-Lean sharp three-term cubic star-moment theorem (`StarMoment`, `ProjectivePlaneSharpness` — PR #147 HEAD commit `86d09bd54`):** explicit finite bounds `cubic_star_moment_two` (`α/4 + 2α²`, `0 ≤ α ≤ 1/8`) and `cubic_star_moment_sharp_second` (`α/4 + (3/2)α² + 28α³`, `0 ≤ α ≤ 1/16`); constructive sharp third-order upper envelope `cubic_star_moment_third_order_upper` (`≤ -4 + ε` as `α → 0` for literal finite nonempty `InterClosed F` with explicit `α₀ = min(1/10000, ε/25000)`); and explicit `PG(2, q)` projective-plane construction over `ZMod q` (`Proj2`, `join_unique`, `card_bundle = q + 1`, `projPlaneFamily_interClosed`, exact rational formulas `projPlane_second_order_quotient`, `projPlane_third_order_quotient`) proving exact `-4` sharpness along primes (`cubic_star_moment_third_order_sharp`), bundled in `frankl_height_six_restrictions_star_moment_headline`.
- **Axioms & Kernel Trust:** Exhaustive `Lean.collectAxioms` sweep across all **12 modules (`273` non-internal declarations, `626` total constants under `FranklHeightSixRestrictions.*`)** reports **0 nonstandard axioms** (`distinct_axioms = [propext, Classical.choice, Quot.sound]`), **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 `decide +kernel`**, and **0 `set_option`** overrides.
- **Safety Addendum Compliance:** Every `.py` and `.js` file under `research/reports/2026-11-29-frankl-height-six/` was treated strictly as data (read/audited as text only, **never executed, compiled, or run**). Every git command in the worktree passed `-c core.hooksPath=/dev/null`.
- **Preserved Research Dossier:** Byte-for-byte unmodified relative to PR #147 initial draft head `86d09bd54104665d7914d00117c6fa4211b811cb` (`git diff --quiet 86d09bd54 HEAD -- research/reports/2026-11-29-frankl-height-six` exit `0`).
- **Preprint & PDF Status:**
  - `preprints/frankl-height-six-restrictions/paper.tex` (**642 lines, 35,994 bytes**, pure ASCII, SHA-256 `512ed40ce5fbc09be3915251f836e4b5c55200caa7c3327d594ca471fee36af4`) claims strictly what Lean proves, with **90/90 unique `\lean{...}` declarations** verified against the fresh `.olean` constant dump (`exit 0`), 0 non-ASCII bytes, 0 `\lean{...}` in math mode, balanced `$` (`384` pairs) and environments (`25`).
  - `preprints/frankl-height-six-restrictions/paper.pdf`: **PRESENT (10 pages, 423,920 bytes, SHA-256 `4c3f69748a3dc41c4fe6cfc1bcfa477dea46c774a0a4847d49a8256386d5d44a`)**, compiled from `paper.tex` (`512ed40ce5fbc09be3915251f836e4b5c55200caa7c3327d594ca471fee36af4`) on TinyTeX.

## Exact Written Claims of PR #147 vs. Original Lean vs. New Repo Lean

| Written claim (PR #147 dossier `research/reports/2026-11-29-frankl-height-six/`) | Relation to PR #138 (`FranklHeightSix`) | Original PR #147 Lean (`@ 86d09bd54`) | New repo Lean (`lean/MathProofs/FranklHeightSixRestrictions/`) | Status / Remaining gap |
|---|---|---|---|---|
| Union-closed Sauer–Shelah height bound `|F| ≤ ∑_{i<h} C(n, i)` | Upper bound complementing PR #138 lower bound `|F| ≥ 4n + 10` | Standalone `.lean` (`frankl-vc-height-sauer-shelah.lean`) | **Proved unconditionally:** `VCHeight.lean` (`card_bound_on_ground`, `counterexample_card_le_sauer_shelah`) | Complete |
| Universal rank-3 plane cap `10 g(P) ≤ 3|F| + 22n` + 6-line exterior cover | Upper-side structural constraint | Standalone `.lean` (`...-universal-plane-full.lean`) | **Proved unconditionally:** `UniversalPlane.lean` (`universal_rank_three_plane_cap`, `six_rank_two_exterior_cover`, `counterexample_universal_rank_three_plane_cap`) | Complete |
| No-cutoff 3-distinct-pair-planes union bound | Structural constraint | Standalone `.lean` (`...-three-pair-distinct-no-cutoff-full.lean`) | **Proved unconditionally:** `ThreePairPlanes.lean` (`three_distinct_pair_planes_no_cutoff`) | Complete |
| Minimal deletion dichotomy, point-witness transfer, two-layer upper-fiber excess | Structural constraint | Standalone `.lean` (`...-finite-reduction-point-witness.lean`, `...-upper-fiber-excess.lean`) | **Proved unconditionally:** `PointWitness.lean` (`minimal_deletion_dichotomy`, `pointSystem_of_minimal`, `card_mul_le_residual_of_two_layers`) | Complete |
| Conditional `40n` linear family-size propagation (`n ≥ 1.8M` and `n ≥ 749,620`) | Conditional upper bound | Standalone `.lean` (`...-linear-20-propagation.lean`) | **Proved (explicitly conditional):** `LinearPropagation.lean` (`conditional_linear_family_bound`, `conditional_sharper_linear_family_bound`) | Complete as conditional theorem |
| Strong rank-3 plane occupancy caps `g + ℓ ≤ t`, `< 0.70t`, `< 0.691t`, `< 0.69t` (`frankl-plane-cap-64m.md`, `frankl-990k-cutoff.md`, `frankl-23000-cutoff.md`) | Upper-side occupancy cap | Written prose + scalar `norm_num` stub only | **NEW paper-to-Lean proved unconditionally:** `PlaneOccupancyCap.lean` (Steps 1–3 + direct `IsMinimum 6 F` corollaries) | Complete |
| Ambient third-intersection large low-rank sets (`> 0.113n`, `0.1242n`, `0.12477n`) & long rank-2 lines (`> 0.02607n`, `0.02925n`, `0.02952n`) at `n ≥ 23,000` (`frankl-ambient-third-intersection.md`, `frankl-23000-cutoff.md`) | Combines with PR #138 `IsMinimum.separating` + `headline` | 58-line scalar `norm_num` stub (`Frankl23000Ambient.lean`) + prose | **NEW paper-to-Lean proved unconditionally:** `AmbientThirdIntersection.lean` (all 3 regimes + direct `IsMinimum 6 F` long-line theorems) | Complete |
| Sharp three-term cubic star-moment asymptotics (`1/4, 3/2, -4`) + `PG(2, q)` sharpness (`frankl-rank-star-moment.md`, HEAD `86d09bd54`) | Independent incidence theorem motivated by rank-4 stars | 71-line scalar identities only (`FranklStarMomentScalar.lean`) + prose + Python script | **NEW paper-to-Lean proved unconditionally:** `StarMoment.lean` + `ProjectivePlaneSharpness.lean` (finite bounds, constructive `-4` upper envelope, literal `InterClosed` `PG(2, q)` construction & prime sharpness) | Complete |
| Finite ground-label cutoffs (`n < 64M` down to `n < 23,000`), high-mass bridge `t ≤ 19n`, projected quartic/cubic cell certificates (`frankl-23000-cutoff.md`, `frankl-23000-high-mass.md`, `frankl-24000-cutoff.md`) | Finite upper bound on `n` | Written prose + `.py`/`.js` scripts (unexecuted per safety addendum) | Not formalized in Lean | **Unformalized** (explicitly excluded from preprint/Lean claims) |

## Environment, TeX Audit, and Commit Lineage

- **Host:** `dominic` (Linux x86_64; disk guard satisfied throughout: `/` `118 GiB` free ≥ `100 GiB` hard floor; `/mnt/HC_Volume_107098187` workshop volume `539 GiB` free; all caches/builds on `/root/projects/math/scratch/verify-147-cache`).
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
  - `e144a0a86` — Union merge `origin/master` (`992c75ee9`, PR #144) into `research/frankl-height-six-restrictions` (**certified Lean + preprint tree head**)
  - `b891fe85f` — Add `VERIFY-147.md` verification receipt (`Lean Action CI` both `push` `49116295767` and `pull_request` `49116300915` PASSED)
  - PDF commit — Commit 10-page compiled `preprints/frankl-height-six-restrictions/paper.pdf` (`4c3f69748a3dc41c4fe6cfc1bcfa477dea46c774a0a4847d49a8256386d5d44a`) and update `VERIFY-147.md`, preprint `README.md`, and `CONTENTS.md`

## 1. Phase A — Fresh Build from Scratch (`-DwarningAsError=true`)

Compiled freshly from commit `e144a0a86` into an empty output directory (`/root/projects/math/scratch/verify-147-cache/fresh147`, with read-only symlinks only to the certified master `MathProofs/FranklHeightSix` `.olean`s) via:

```bash
nice -n 10 taskset -c 8-15 lean -DwarningAsError=true -R . -o "$FRESH/$rel.olean" -i "$FRESH/$rel.ilean" "$rel.lean"
```

Every module exited `0` with **0 errors and 0 warnings** (total fresh wall time **53.79s**):

| # | Module | Lines | Exit | Wall Time |
|---:|---|---:|---:|---:|
| 1 | `MathProofs/FranklHeightSixRestrictions/VCHeight` | 152 | 0 | 1.27s |
| 2 | `MathProofs/FranklHeightSixRestrictions/Normalized` | 402 | 0 | 1.49s |
| 3 | `MathProofs/FranklHeightSixRestrictions/UniversalPlane` | 856 | 0 | 2.69s |
| 4 | `MathProofs/FranklHeightSixRestrictions/ThreePairPlanes` | 609 | 0 | 4.19s |
| 5 | `MathProofs/FranklHeightSixRestrictions/PointWitness` | 499 | 0 | 1.66s |
| 6 | `MathProofs/FranklHeightSixRestrictions/LinearPropagation` | 332 | 0 | 2.02s |
| 7 | `MathProofs/FranklHeightSixRestrictions/PlaneOccupancyCap` | 1,692 | 0 | 7.55s |
| 8 | `MathProofs/FranklHeightSixRestrictions/AmbientThirdIntersection` | 1,457 | 0 | 8.16s |
| 9 | `MathProofs/FranklHeightSixRestrictions/StarMoment` | 1,585 | 0 | 18.69s |
| 10 | `MathProofs/FranklHeightSixRestrictions/ProjectivePlaneSharpness` | 700 | 0 | 2.81s |
| 11 | `MathProofs/FranklHeightSixRestrictions/Main` | 160 | 0 | 1.82s |
| 12 | `MathProofs/FranklHeightSixRestrictions` | 1 | 0 | 1.44s |
| | **Total** | **8,445** | **0** | **53.79s** |

## 2. Phase B — Static Scan, Exhaustive Axiom Audit, Negative Controls, Clash Check, and Preprint Audit

### 2.1 Static forbidden-construct scan (`exit 0`)

Scanned all 12 new `.lean` files (after stripping comments) for `sorry`, `admit`, `native_decide`, `decide +kernel`, `axiom`, `opaque`, `implemented_by`, `@[extern`, `unsafe`, `set_option`, `#print axioms`, and `partial def`:

```text
Scanned 12 Lean files, hits=0
```

### 2.2 Exhaustive `Lean.collectAxioms` sweep (`exit 0`)

```text
COLLECT_AXIOMS_TOTAL=273 ALL_CONSTANTS=626 NONSTANDARD=0
```

### 2.3 Well-typed custom-axiom negative control (`exit 1` as expected)

```text
CAUGHT_CUSTOM_AXIOM=bogusProof
/root/projects/math/scratch/verify-147-cache/tmp/neg_axiom.lean:6:0: error: caught bogusProof
CUSTOM_AXIOM_NEG_CONTROL=PASS (exit=1)
```

### 2.4 Verbatim `#print axioms` on major public theorems (`exit 0`)

```text
'FranklHeightSixRestrictions.counterexample_card_le_sauer_shelah' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.isMinimum_complement_params' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.counterexample_universal_rank_three_plane_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.six_rank_two_exterior_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.three_distinct_pair_planes_no_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.minimal_deletion_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.pointSystem_of_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.card_mul_le_residual_of_two_layers' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.conditional_linear_family_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.conditional_sharper_linear_family_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.rank_three_u_le_t' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.rank_three_double_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.isMinimum_rank_three_occupancy_cap_70' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.isMinimum_rank_three_occupancy_cap_691' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.isMinimum_rank_three_occupancy_cap_69' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.AmbientThirdIntersection.weighted_star_triple_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.AmbientThirdIntersection.exists_large_low_rank_low' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.AmbientThirdIntersection.exists_large_low_rank_middle' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.AmbientThirdIntersection.exists_large_low_rank_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.AmbientThirdIntersection.isMinimum_exists_long_line_low' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.AmbientThirdIntersection.isMinimum_exists_long_line_middle' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.AmbientThirdIntersection.isMinimum_exists_long_line_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.StarMoment.cubic_star_moment_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.StarMoment.cubic_star_moment_sharp_second' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.StarMoment.cubic_star_moment_third_order_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectivePlaneSharpness.projPlaneFamily_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectivePlaneSharpness.projPlane_second_order_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectivePlaneSharpness.projPlane_third_order_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.ProjectivePlaneSharpness.cubic_star_moment_third_order_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.frankl_height_six_restrictions_isMinimum_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSixRestrictions.frankl_height_six_restrictions_star_moment_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.5 Full `import Mathlib` open-namespace clash check (`exit 0`)

Importing `Mathlib` + `MathProofs.FranklHeightSixRestrictions` and opening `FranklHeightSixRestrictions`, `AmbientThirdIntersection`, `StarMoment`, and `ProjectivePlaneSharpness` simultaneously resolves `@frankl_height_six_restrictions_isMinimum_headline` and `@frankl_height_six_restrictions_star_moment_headline` with zero clashes (`MATHLIB_CLASH_CHECK=PASS`, exit `0`).

### 2.6 Preprint `paper.tex` static & declaration-cross-reference audit (`exit 0`)

```text
paper.tex bytes=35994 sha256=512ed40ce5fbc09be3915251f836e4b5c55200caa7c3327d594ca471fee36af4 non_ascii=0
balanced_dollars=384 inline_lean_in_math=0 display_lean_in_math=0 align_lean_in_math=0
balanced_envs=25
total_unique_lean_refs=90 missing=0
```

## 3. Phase C — Independent `leanchecker` Kernel Replay (1 Core Pinned)

Executed against the fresh `.olean` directory (`/root/projects/math/scratch/verify-147-cache/fresh147`) with `nice -n 10 taskset -c 9 leanchecker`:

```text
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.VCHeight                4.38s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.Normalized              4.52s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.UniversalPlane          5.02s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.ThreePairPlanes         4.87s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.PointWitness            4.59s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.LinearPropagation       4.70s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.PlaneOccupancyCap       5.72s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.AmbientThirdIntersection   5.77s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.StarMoment              6.59s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.ProjectivePlaneSharpness   5.05s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions.Main                    4.81s
LEANCHECKER OK MathProofs.FranklHeightSixRestrictions                        46.44s
LEANCHECKER --fresh OK MathProofs.FranklHeightSixRestrictions               411.78s
```

Nonexistent-module negative control (`exit 1` as expected):

```text
$ nice -n 10 taskset -c 9 leanchecker MathProofs.FranklHeightSixRestrictions.NoSuchModule
uncaught exception: Could not find any oleans for: MathProofs.FranklHeightSixRestrictions.NoSuchModule
LEANCHECKER_NEG_CONTROL=PASS (exit=1)
```
