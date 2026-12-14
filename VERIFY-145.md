# Verification Receipt — PR #145 (`research/urm-treewidth-kotzig`)

## Summary Verdict

- **Overall Bar Verdict:** `PARTIAL` (Lean/mathematical verification **PASS** unconditionally on the full written headline — optimization, companion exact signed counting, and bipartite DFVS reduction + treewidth lifting; `paper.pdf` compilation **PENDING** on a TeX-equipped host).
- **Lean & Mathematical Bar:** **PASS** — the entire mathematical and algorithmic headline of PR #145 (`research/reports/2026-11-29-urm-treewidth/`) is formalized unconditionally in the repository `lean/` package at the pinned toolchain (`leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`), comprising **14 submodules plus umbrella** (`lean/MathProofs/URMTreewidth/*.lean` + `lean/MathProofs/URMTreewidth.lean`, **15 files, 14,789 lines**), wired into the default build via `lean/Mathproofs.lean`:
  1. **Kotzig's bridge theorem, rank-certificate equivalence, and sparse forest state bounds** (`Basic`, `Kotzig`, `Certificate`, `Boundary`, `Forest`, `Glue`, `State`): `URMTreewidth.kotzig_bridge`, `URMTreewidth.exists_rankCert_iff_isUniquelyRestricted`, `URMTreewidth.thresholdJoin` (0 axioms), `URMTreewidth.bottleneckVal_union_eq_mmJoinList`, `URMTreewidth.card_mmTable_le`, `URMTreewidth.glue`, and `URMTreewidth.card_bagState_le` (`≤ 2^((|B| + 1) * (6 * Nat.log 2 (|B| + 1) + 15))`).
  2. **Weighted and unweighted treewidth optimizer** (`NiceTD`, `Realize`, `DP`): deterministic computable DP `URMTreewidth.urmOptimizer` proved unconditionally exact (`URMTreewidth.urmOptimizer_eq_maxWeightURM`, `URMTreewidth.urmOptimizer_eq_maxCardURM`) with explicit transition-work bound `URMTreewidth.dpWork_le` (`dpWork td ≤ td.nodeCount * 2^((t + 2) * (18 * Nat.log 2 (t + 2) + 72))`).
  3. **Companion exact signed treewidth counting DP** (`Counting`, `CountDP`): computable signed integer DPs `URMTreewidth.urmCounter`, `URMTreewidth.urmSpectrum`, and `URMTreewidth.urmMaxCount` over the exact same canonical bag states and `2^{O(t log(t+1))} · |T|` transition structure, proved unconditionally exact (`URMTreewidth.signedPeel_urm_indicator`, `URMTreewidth.signed_sum_jointOrder2_pinned`, `URMTreewidth.signedGlue_weakOrder`, `URMTreewidth.sum_ordWitness_eq_derivSign`, `URMTreewidth.urmCounter_eq_card_urm`, `URMTreewidth.urmSpectrum_eq_card_urm_size`, `URMTreewidth.urmMaxCount_eq_card_max_urm`; bundled with the optimizer in `URMTreewidth.urm_treewidth_headline`).
  4. **Bipartite DFVS-to-URM reduction and treewidth lifting** (`Reduction`): for every finite loopless digraph `D`, `URMTreewidth.gadgetGraph D` is bipartite on `2|V| + 2|A|` vertices (`URMTreewidth.gadgetGraph_bipartite`, `URMTreewidth.card_gadgetVert`), satisfies `maxCardURM (gadgetGraph D) = |A| + maxInducedDAG D` and `maxCardURM (gadgetGraph D) + dfvs D = |A| + |V|` (`URMTreewidth.maxCardURM_gadgetGraph_eq`, `URMTreewidth.maxCardURM_gadgetGraph_add_dfvs`), and lifts any width-`t` tree decomposition of `D.underlying` to an explicit valid tree decomposition `URMTreewidth.liftedTreeDecomp` of width `≤ max (2 * t + 1) 2` (`URMTreewidth.liftedTreeDecomp_width_le`; bundled in `URMTreewidth.urm_dfvs_bipartite_reduction_headline`).
- **Axioms:** Exhaustive check across **all 1,388 declarations** in `URMTreewidth.*` reports **0 non-standard axioms** (only `[propext, Classical.choice, Quot.sound]`; `URMTreewidth.thresholdJoin` uses no axioms), **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 `decide +kernel`**, and **0 `set_option maxHeartbeats`** overrides.
- **Preprint & PDF Status:**
  - `preprints/urm-treewidth-kotzig/paper.tex` (**588 lines, 31,646 bytes**, pure ASCII, SHA-256 `30e36da1f02ccdbf7ae5552c5d8a6f48307717d1b2d19ff50e5b83ea62405718`) claims strictly what Lean proves, with **188/188 `\lean{...}` references (91 unique declarations)** verified against the fresh `.olean` constant dump (`0` missing).
  - `paper.pdf` is **PENDING compilation on a TeX-equipped host**: the verification host (`dominic`) has only plain TeX (`texlive-base` / `texlive-binaries`: `pdftex`, `luatex`, `xetex`) and lacks LaTeX (`pdflatex`, `xelatex`, `lualatex`, `article.cls`, `amsmath.sty`, `pdflatex.fmt`) and `tectonic`; fleet standing rules prohibit fresh software installations without explicit owner permission.
- **Preserved Dossier:** Byte-for-byte unmodified (`git diff --quiet a377d5c0c HEAD -- research/reports/2026-11-29-urm-treewidth` exit `0`). All 11 executable replay scripts and all 4 original helper Lean files pass at the repository pin.

## Exact Written Claims vs. Original PR Lean vs. New Repo Lean

| Written claim (PR #145 dossier) | Original PR #145 Lean (`research/reports/2026-11-29-urm-treewidth/`) | New repo Lean (`lean/MathProofs/URMTreewidth/`) | External / outside Lean scope |
|---|---|---|---|
| Kotzig's bridge theorem + rational rank-certificate characterization of URMs (`README.md`) | Not formalized in Lean (checked empirically by Python script) | **Proved unconditionally:** `kotzig_bridge`, `exists_rankCert_iff_isUniquelyRestricted` | None |
| Boundary bottleneck join, sparse parent forest, rational order amalgamation (`README.md`) | 3 standalone primitive files: `Boundary.lean` (`URMBoundary.thresholdJoin`), `Forest.lean` (`URMForest.existsParents`, `URMForest.closureIff`), `Glue.lean` (`URMGlue.glue`) | **Proved unconditionally with full graph semantics:** `thresholdJoin`, `bottleneckVal_union_eq_mmJoinList`, `card_mmTable_le`, `glue`, `card_bagState_le` | None |
| Deterministic weighted/unweighted URM treewidth optimizer in `2^{O(t log(t+1))} · |T|` transitions (`README.md`) | Not formalized in Lean (JS prototypes only) | **Proved unconditionally:** `urmOptimizer`, `urmOptimizer_eq_maxWeightURM`, `urmOptimizer_eq_maxCardURM`, `dpWork_le` | Word-RAM bit complexity, Korhonen width-`2t+1` decomposition construction |
| Companion exact signed treewidth counting DP: total count, full cardinality spectrum, max-URM count (`counting/README.md`) | 1 standalone algebraic recurrence file: `counting/Audit.lean` (`URMSigned.delannoyMass`, `URMSigned.signedPeelMass`) | **Proved unconditionally end-to-end:** `signed_sum_jointOrder2_pinned`, `signedGlue_weakOrder`, `signedPeel_urm_indicator`, `sum_ordWitness_eq_derivSign`, `urmCounter_eq_card_urm`, `urmSpectrum_eq_card_urm_size`, `urmMaxCount_eq_card_max_urm` | Bodlaender–Hagerup logarithmic-depth balancing, fast Kronecker/polynomial convolution, forced/forbidden-edge filter mode |
| Bipartite DFVS-to-URM reduction + lifted tree decomposition of width `≤ max(2t+1, 2)` (`README.md`) | Not formalized in Lean (JS replay only) | **Proved unconditionally:** `gadgetGraph_bipartite`, `card_gadgetVert`, `maxCardURM_gadgetGraph_eq`, `maxCardURM_gadgetGraph_add_dfvs`, `liftedTreeDecomp`, `liftedTreeDecomp_width_le` | External complexity assumption (ETH) and Bonamy et al. DFVS lower bound; height-two poset jump-number phrasing |

## Environment, TeX Audit, and Commit Lineage

- **Host:** `dominic` (Linux x86_64; `/` 118 GiB free ≥ 100 GiB floor; `/mnt/HC_Volume_107098187` 547 GiB free).
- **Toolchain:** `leanprover/lean4:v4.35.0` (`/root/projects/math/scratch/verify-138-cache/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean` and `leanchecker`).
- **Mathlib pin:** `56a005855ea17e0b0958f73ec801ae140b0a1679` (exact `lean/lakefile.lean` pin on `origin/master`).
- **TeX availability audit on `dominic`:**
  ```text
  $ for b in pdflatex xelatex lualatex tectonic latexmk tex; do command -v $b && $b --version | head -n 1 || echo "MISSING: $b"; done
  MISSING: pdflatex
  MISSING: xelatex
  MISSING: lualatex
  MISSING: tectonic
  MISSING: latexmk
  /usr/bin/tex
  TeX 3.141592653 (TeX Live 2025/Debian)

  $ dpkg -l | grep -i texlive
  ii  texlive-base     2025.20260124-1              all    TeX Live: Essential programs and files
  ii  texlive-binaries 2025.20250727.75242+ds-5build1 amd64 Binaries for TeX Live

  $ kpsewhich article.cls pdflatex.fmt
  (exit 1, no output — plain TeX only; LaTeX and Tectonic absent)
  ```
- **Commit lineage on `research/urm-treewidth-kotzig` (mirrored to `lane/math-verify-145-wip-20261213`):**
  - `a377d5c0c` — Original PR #145 base commit
  - `5dc43c15c` — Clean merge of `origin/master` (`c8d61c150`, PR #138) into `research/urm-treewidth-kotzig`
  - `a0f1ed893` — `Basic.lean`, `Kotzig.lean`, `Certificate.lean`
  - `cb3f32b9a` — `Boundary.lean`, `Forest.lean`, `Glue.lean`, `NiceTD.lean`
  - `6f14c9253` — `State.lean`, `Realize.lean`, `DP.lean`, `Reduction.lean` (`Lean Action CI` run `49090313422`: `success`)
  - `533ee005f` — `Counting.lean` + refactored `DP.lean` (`Lean Action CI` run `49093257776`: `success`)
  - `2e9d33f3f` — `CountDP.lean`, `Main.lean`, `URMTreewidth.lean`, `lean/Mathproofs.lean` (`Lean Action CI` run `49098960146`: `success`; exact certified Lean head)
  - `e3efd8541` — `lean/docs/urm-treewidth-kotzig.md`, `preprints/urm-treewidth-kotzig/paper.tex`, `preprints/urm-treewidth-kotzig/README.md`, `CONTENTS.md`

## 1. Clean-Archive Fresh Build (`-DwarningAsError=true`)

Certified from a clean `git archive 2e9d33f3f749a8ee021cdb32089f6e9ddb6067ee` export into `/root/projects/math/scratch/verify-145-cache/cert/tree` and freshly compiled into an empty output directory (`/root/projects/math/scratch/verify-145-cache/cert/build`) with `lean -DwarningAsError=true -R "$CERT/tree/lean"` (0 errors, 0 warnings, total wall time **92.34s**):

| # | Module | Lines | Exit | Wall Time |
|---:|---|---:|---:|---:|
| 1 | `MathProofs/URMTreewidth/Basic` | 267 | 0 | 1.42s |
| 2 | `MathProofs/URMTreewidth/Kotzig` | 832 | 0 | 6.68s |
| 3 | `MathProofs/URMTreewidth/Certificate` | 271 | 0 | 1.56s |
| 4 | `MathProofs/URMTreewidth/Boundary` | 762 | 0 | 2.05s |
| 5 | `MathProofs/URMTreewidth/Forest` | 423 | 0 | 1.64s |
| 6 | `MathProofs/URMTreewidth/Glue` | 206 | 0 | 1.40s |
| 7 | `MathProofs/URMTreewidth/NiceTD` | 258 | 0 | 1.51s |
| 8 | `MathProofs/URMTreewidth/State` | 750 | 0 | 2.63s |
| 9 | `MathProofs/URMTreewidth/Realize` | 1,829 | 0 | 5.97s |
| 10 | `MathProofs/URMTreewidth/DP` | 1,430 | 0 | 11.68s |
| 11 | `MathProofs/URMTreewidth/Reduction` | 1,551 | 0 | 3.91s |
| 12 | `MathProofs/URMTreewidth/Counting` | 2,045 | 0 | 8.99s |
| 13 | `MathProofs/URMTreewidth/CountDP` | 4,030 | 0 | 41.11s |
| 14 | `MathProofs/URMTreewidth/Main` | 121 | 0 | 1.50s |
| 15 | `MathProofs/URMTreewidth` (umbrella) | 14 | 0 | 1.29s |
| | **Total (15 files)** | **14,789** | **0** | **92.34s** |

## 2. Verbatim `#print axioms` & Exhaustive Namespace Axiom Audit

### Verbatim `#print axioms` on all 28 headline theorems (`EXIT=0`)

```text
'URMTreewidth.kotzig_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.exists_rankCert_iff_isUniquelyRestricted' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.thresholdJoin' does not depend on any axioms
'URMTreewidth.bottleneckVal_union_eq_mmJoinList' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.card_mmTable_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.glue' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.card_bagState_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.dpWork_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.urmOptimizer_eq_maxWeightURM' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.urmOptimizer_eq_maxCardURM' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.signed_sum_jointOrder2_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.signedGlue_weakOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.signedPeel_urm_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.sum_peelSum_eq_card_urm' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.sum_peelSum_size_eq_card_urm' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.urmSpectrum_eq_card_urm_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.urmCounter_eq_card_urm' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.urmMaxCount_eq_card_max_urm' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.gadgetGraph_bipartite' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.card_gadgetVert' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.maxCardURM_gadgetGraph_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.maxCardURM_gadgetGraph_add_dfvs' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.liftedTreeDecomp_width_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.urm_kotzig_certificate_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.urm_optimizer_treewidth_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.urm_counting_treewidth_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.urm_treewidth_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMTreewidth.urm_dfvs_bipartite_reduction_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Exhaustive `Lean.collectAxioms` scan across all `URMTreewidth.*` declarations (`EXIT=0`)

```text
EXHAUSTIVE_AXIOMS checked=1388 non_standard=0
ALL_AXIOMS_EXIT=0
```

## 3. Independent `leanchecker` Replay

Binary: `/root/projects/math/scratch/verify-138-cache/elan/toolchains/leanprover--lean4---v4.35.0/bin/leanchecker`.

### Nonexistent-module control

```text
$ LEAN_PATH="$OUT:$BASE_LP" $TC/bin/leanchecker MathProofs.URMTreewidth.DoesNotExist
uncaught exception: Could not find any oleans for: MathProofs.URMTreewidth.DoesNotExist
CONTROL_EXIT=1
```

### Double per-module `leanchecker` replay (14 submodules + umbrella × 2 = 30 checks, all `EXIT=0`)

```text
LEANCHECKER_RUN1 Basic          EXIT=0 TIME=8.95s
LEANCHECKER_RUN1 Kotzig         EXIT=0 TIME=10.81s
LEANCHECKER_RUN1 Certificate    EXIT=0 TIME=9.18s
LEANCHECKER_RUN1 Boundary       EXIT=0 TIME=9.25s
LEANCHECKER_RUN1 Forest         EXIT=0 TIME=9.11s
LEANCHECKER_RUN1 Glue           EXIT=0 TIME=9.32s
LEANCHECKER_RUN1 NiceTD         EXIT=0 TIME=9.13s
LEANCHECKER_RUN1 State          EXIT=0 TIME=9.09s
LEANCHECKER_RUN1 Realize        EXIT=0 TIME=9.41s
LEANCHECKER_RUN1 DP             EXIT=0 TIME=14.92s
LEANCHECKER_RUN1 Reduction      EXIT=0 TIME=9.41s
LEANCHECKER_RUN1 Counting       EXIT=0 TIME=11.06s
LEANCHECKER_RUN1 CountDP        EXIT=0 TIME=13.18s
LEANCHECKER_RUN1 Main           EXIT=0 TIME=8.96s
LEANCHECKER_RUN1 URMTreewidth   EXIT=0 TIME=32.54s
LEANCHECKER_RUN2 Basic          EXIT=0 TIME=9.66s
LEANCHECKER_RUN2 Kotzig         EXIT=0 TIME=10.80s
LEANCHECKER_RUN2 Certificate    EXIT=0 TIME=9.55s
LEANCHECKER_RUN2 Boundary       EXIT=0 TIME=9.51s
LEANCHECKER_RUN2 Forest         EXIT=0 TIME=9.65s
LEANCHECKER_RUN2 Glue           EXIT=0 TIME=9.73s
LEANCHECKER_RUN2 NiceTD         EXIT=0 TIME=10.07s
LEANCHECKER_RUN2 State          EXIT=0 TIME=10.58s
LEANCHECKER_RUN2 Realize        EXIT=0 TIME=9.81s
LEANCHECKER_RUN2 DP             EXIT=0 TIME=16.44s
LEANCHECKER_RUN2 Reduction      EXIT=0 TIME=10.39s
LEANCHECKER_RUN2 Counting       EXIT=0 TIME=11.59s
LEANCHECKER_RUN2 CountDP        EXIT=0 TIME=14.07s
LEANCHECKER_RUN2 Main           EXIT=0 TIME=8.86s
LEANCHECKER_RUN2 URMTreewidth   EXIT=0 TIME=26.20s
```

### Full `--fresh` transitive kernel replay (`EXIT=0`)

```text
$ LEAN_PATH="$OUT:$BASE_LP" $TC/bin/leanchecker --fresh MathProofs.URMTreewidth
LEANCHECKER_FRESH MathProofs.URMTreewidth EXIT=0 TIME=148.99s
```

## 4. Forbidden-Token, Layout, Preprint Static Check, and SHA-256 Digests

- **Lean lint & forbidden-token scan** (`sorry`, `admit`/`admits`, `axiom`, `native_decide`, `decide +kernel`, `maxHeartbeats`, `unsafe`, `implemented_by`, `@[extern]`, `skipKernelTC`, line length ≤ 100 chars, 0 tabs, 0 trailing spaces):
  ```text
  CERT_LINT FILES=15 TOTAL_LINES=14789 ISSUES=0
  ```
- **Preprint `preprints/urm-treewidth-kotzig/paper.tex` static & `\lean{...}` cross-check** against the fresh `CONSTANTS_COUNT=1388` dump:
  ```text
  PAPER_TEX_SHA256=30e36da1f02ccdbf7ae5552c5d8a6f48307717d1b2d19ff50e5b83ea62405718
  LINES=588 BYTES=31646 NON_ASCII=0
  BRACE_DEPTH=0 MIN_DEPTH=0 ENV_STACK=[] ENV_ERR=[]
  LABELS=18 REFS=13 MISSING_REFS=[]
  BIBS=6 CITES=8 MISSING_CITES=[]
  LEAN_REFS=188 UNIQUE_LEAN=91 MISSING_LEAN=[]
  PAPER_TEX_VALID=OK
  ```
- **SHA-256 digests of all 15 certified Lean files:**
  ```text
  8e3c25f102b3d14647cae888a23246733114bfaeb9f5b9315fef45f9789382d6     14  lean/MathProofs/URMTreewidth.lean
  90ecffe5347ad11a8552d46e98e55bb73f664afe294c5b6d539ff8ae57fbfab6    267  lean/MathProofs/URMTreewidth/Basic.lean
  eddc0f0585425f4b0ce7b4359c96f5cea1919f91671c7efd766c5124cc5be374    762  lean/MathProofs/URMTreewidth/Boundary.lean
  09bc8e491f105f4f9fd8cd0d995963701a2984eaf168e92e77dac7871170c6ba    271  lean/MathProofs/URMTreewidth/Certificate.lean
  1fb861e4e1340c76eb874ee1c634c92b5e15d6004fb0cd8fa37e8bae023e194f   4030  lean/MathProofs/URMTreewidth/CountDP.lean
  4d09063528a3c0c98c15c9d9feb33f5cbc0e0ea6998ccc43962c9d16e301d452   2045  lean/MathProofs/URMTreewidth/Counting.lean
  65e5398567fec01691dc6ac65d054b0995361412dfa5a787e30b3d525579e207   1430  lean/MathProofs/URMTreewidth/DP.lean
  f54fd56cad60cc9c3ce740cecae5e8102050429ba19783b0bcc0de499e982b31    423  lean/MathProofs/URMTreewidth/Forest.lean
  0dc29237d8a519efc83dd7a570e72f60e33faa9a31e961ddb0743605bd240898    206  lean/MathProofs/URMTreewidth/Glue.lean
  5eb878b4640710405d2ad74b0d109754ace72b28f6305db2280da4f92a5d1833    832  lean/MathProofs/URMTreewidth/Kotzig.lean
  1c1fd1aee7a8668c412023cb7c93c5e3247283d675ebfb8c97e3b389d28bb131    121  lean/MathProofs/URMTreewidth/Main.lean
  5eaeec327eab7ae126636f43e8b75c750d4c1a99ae9aaecd6d6b6c4d4777d15f    258  lean/MathProofs/URMTreewidth/NiceTD.lean
  2cabfd69e136c9bf9d2cd39a8f31aeb950558190bc97a1e37a19ac0d47028f54   1829  lean/MathProofs/URMTreewidth/Realize.lean
  11de183ec604ed1f459bedb5e4374384de56446e7706a6be1eac278850e76d54   1551  lean/MathProofs/URMTreewidth/Reduction.lean
  6e878781827dfbde5b9cd99d74f1c1f1f7a6cf160b4f9195e29f5a5f98b931d3    750  lean/MathProofs/URMTreewidth/State.lean
  ```

## 5. Preserved Dossier Audit (`research/reports/2026-11-29-urm-treewidth/`)

### Dossier invariance

```text
$ git diff --quiet a377d5c0c HEAD -- research/reports/2026-11-29-urm-treewidth
DOSSIER_INVARIANT=OK (exit 0)
```

### All 11 executable dossier replay scripts (`11/11 EXIT=0`)

| # | Command (from `research/reports/2026-11-29-urm-treewidth/`) | Exit | Verbatim summary output |
|---:|---|---:|---|
| 1 | `node symbolic/bridge-alias.js` | 0 | `{"leftPerfectMatchings":1,"rightPerfectMatchings":1,"unionPerfectMatchings":5}` |
| 2 | `(cd symbolic && node exhaust.js)` | 0 | `{"graphs":76,"tests":152,"joins":12618,"maxWidth":3}` |
| 3 | `node symbolic/lift-census.js` | 0 | `{"tests":1025,"globalOrders":3053,"ties":2802,"pinningFailures":600}` |
| 4 | `node urm-bipartite-eth-replay.js` | 0 | `{"cases":289,"states":357838}` |
| 5 | `(cd counting && node replay.js 20)` | 0 | `{"tests":1046,"records":720981,"joins":125198}` and `{"tests":200,"contradictions":64}` |
| 6 | `(cd symbolic && node replay.js 50 2 8)` | 0 | `{"calls":5135,"merges":3569,"joins":343,"records":6124,"graphs":50,"nonbip":27}` and `{"deterministic_fixtures":4}` |
| 7 | `python3 urm-independent-kotzig-and-boundary-check.py` | 0 | `exhaustive graphs 33868 matchings 718921 randomized boundary glues 4000` |
| 8 | `node urm-treewidth-kotzig-transition-replay.js` | 0 | `{"tests":3626,"yes":226,"nodes":48657,"graphs":850,"maxWidth":3}` |
| 9 | `node symbolic/adversarial.js` | 0 | `{"tests":1536,"joins":165014,"width":2,"graphs":512}` |
| 10 | `node urm-treewidth-kotzig-numeric-optimizer-replay.js` | 0 | `{"trials":35,"calls":45633,"joins":5543,"width":3}` |
| 11 | `node urm-treewidth-kotzig-numeric-optimizer-widthtwo-replay.js` | 0 | `{"trials":140,"calls":127282,"joins":27269,"width":2}` |

### All 4 original dossier `.lean` files compile-checked at repo pin (`4/4 EXIT=0`)

```text
--- CHECK research/reports/2026-11-29-urm-treewidth/Boundary.lean ---
'URMBoundary.thresholdJoin' does not depend on any axioms
EXIT=0
--- CHECK research/reports/2026-11-29-urm-treewidth/Forest.lean ---
'URMForest.existsParents' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMForest.closureIff' does not depend on any axioms
EXIT=0
--- CHECK research/reports/2026-11-29-urm-treewidth/Glue.lean ---
'URMGlue.glue' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
--- CHECK research/reports/2026-11-29-urm-treewidth/counting/Audit.lean ---
'URMSigned.delannoyMass' depends on axioms: [propext, Quot.sound]
'URMSigned.signedPeelMass' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
```

## 6. GitHub Actions CI (`Lean Action CI`)

- Run `49090313422` (`6f14c9253`): `completed` / `success`
- Run `49093257776` (`533ee005f`): `completed` / `success`
- Run `49098960146` (`2e9d33f3f` — complete 15-file `URMTreewidth` Lean build via `lean/Mathproofs.lean`): `completed` / `success` (`https://github.com/derekblair/math-proofs/actions/runs/49098960146`)
- Subsequent documentation-only commits (`e3efd8541` and this `VERIFY-145.md` commit) do not modify any file under `lean/`; final branch CI on `research/urm-treewidth-kotzig` is verified green upon push.
