# Verification of `PLAN_D6_v2.md` (`STRC6/d6sat/PLAN_D6_v2_CHECK.md`)

- **Date:** 2026-11-30 (PST)
- **Reviewer Role:** Fresh, independent plan-fix verification (`BRIEF_D6REV.md` Part B).
- **Target Checked:** [`STRC6/d6sat/PLAN_D6_v2.md`](file:///workspace/research/STRC6/d6sat/PLAN_D6_v2.md) (`484` lines, SHA-256 `bba6a64b9f2502d58d6b2013d18a2d6fcb052bdfe7ac6d4e7545e5f9645166d4` — verified `OK` against `PLAN_D6_v2.md.sha256`).
- **References Audited (read-only):** [`STRC6/d6sat/CRITIQUE_D6.md`](file:///workspace/research/STRC6/d6sat/CRITIQUE_D6.md) (`ee6db2f3...`, `OK`), [`STRC6/d6sat/run_low_d6_candidate_v2.sh`](file:///workspace/research/STRC6/d6sat/run_low_d6_candidate_v2.sh) (`db0e3d21...`), [`STRC6/d6sat/RUNNER_REVIEW2.md`](file:///workspace/research/STRC6/d6sat/RUNNER_REVIEW2.md), [`STRC6/tools/tinycap.py`](file:///workspace/research/STRC6/tools/tinycap.py), [`STRC6/tools/leancap_candidate_v3.py`](file:///workspace/research/STRC6/tools/leancap_candidate_v3.py), [`/workspace/tools/cake_lpr/cake_lpr_safe`](file:///workspace/tools/cake_lpr/cake_lpr_safe), Lean `v4.33.1` sources (`Lean/Elab/Frontend.lean`, `Lean/Environment.lean`, `Lean/Util/CollectAxioms.lean`), and pinned Mathlib `SimpleGraph/*.lean`.
- **Method & Safety Compliance:** Strictly read-only outside this file (`+.sha256`) and tiny Python arithmetic checks in `/tmp/d6rev/` (`nice -n 19`, `timeout 300`, `ulimit -v 1500000`). Zero Lean builds, zero LRAT, zero `cake_lpr`, zero real runner runs.

---

## (1) Item-by-Item Resolution Check Against `CRITIQUE_D6.md` (`B1, B2, M1–M3, m1–m5`)

| Critique ID | Issue in `PLAN_D6.md` | Resolution in `PLAN_D6_v2.md` | Verdict |
|---|---|---|---|
| **[B1]** | Reusing `STRC6/run_low_d5.sh` mutates frozen `d5_batch/run_low_d5.log`, lacks `flock` & `MAXWAIT` `rc=75` | Replaced everywhere with patched `STRC6/d6sat/run_low_d6.sh` (`L12, L18, L65–67, L101–102, L252, L257–272, L397, L468, L475, L480`; zero live references to `run_low_d5.sh`). Logs strictly to `/tmp/D6SAT/run_low_d6.log`, shares `/tmp/strc6_lean.lock`, honors `MAXWAIT` `rc=75`. | **RESOLVED** *(minor update F4a: Gate 0R should start from `run_low_d6_candidate_v2.sh` + `RUNNER_REVIEW2.md` §5 4-line diff + `chmod 0755`)* |
| **[B2]** | Lean memory-metric ambiguity, Pitfalls A–C (`@[expose]`, `#eval` in `module`, weak 5-line Gate 0A & `Core.Budget` razor edge), missing Fallback F3 `CNFBridge_D6` | Locks primary architecture to **`module` + `--setup`** targeting **`TOTAL VmRSS ≤ 1 GB`** (`≤ 540 MB` pure-`Init` + `755–955 MB` across 18 Mathlib modules), adds `@[expose] public section` (Pitfall A, `L357–359`), makes `EmitCore_D6`/`EmitC6_D6_*` plain non-`module` pure-`Init` (Pitfall B, `L309–310, L360–362` — verified valid in Lean `v4.33.1` `Frontend.lean:385` & `Environment.lean:2078-2105`), splits `Core.Budget` into `Budget_A`/`Budget_B` + upgrades Gate 0A to a realistic ~300-LOC `DegreeSum+Zify+Linarith` proof + thin `LineGraph+Metric` probe (Pitfall C, `L321–322, L363–367, L476`), and documents Fallback F3 Legacy Design S1 with explicit `~50`-LOC `CNFBridge_D6` (`L345`) under the `≤ 2000 MB` both-agree / `> 2 GB` user-escalation rules (`L286–295, L341, L353, L467, L478–479`). | **MOSTLY RESOLVED — 2 new structural bugs introduced (F2, F3 below)** |
| **[M1]** | Circular import `E2Bounds_D6` (#32) vs `ProfileSortD6_Stage3` (#34) | Fixed cleanly in BOTH Primary (`ProfileSortD6_Stage1 → ProfileSortD6_Stage3 → E2Helpers_D6 → E2Bounds_D6 → ReduceD6`, `L327–331, L380–381`) and Fallback F3 (`frozen ProfileSortD5 → E2Helpers_D6 → E2Bounds_D6`, `L347–348, L379–382`). Zero cycle on `E2Bounds_D6`. | **RESOLVED** *(minor ASCII diagram tweak F4d)* |
| **[M2]** | `CutsD6_*` cut volume underestimated `3–8×` (`21,966` raw / `~10,322` core cuts across 6/10 fixed shards) | Replaced 10 fixed cut shards with dynamic Phase 1C auto-sharding enforcing **BOTH `≤ 400` core cuts AND `≤ 60` leaves/shard**, plus automatic `a`/`b` sub-chunking via `++` for any individual `> 400`-core-cut leaf (`L21, L262–263, L277, L307, L310, L469`). Expected `~36–40` tiny pure-`Init` shards (`≤ 1.4 MiB` `.olean`, `RssAnon ≤ 160 MB`). | **RESOLVED** |
| **[M3]** | Missing `S11` SAT controls (`k11 ∈ {1,2,3}`), `P9` `useT2m=true` mismatch, missing `(14,7)(0,5,0)` in Gate 0B | Added all 3 verified `S11` SAT controls (`J01 k11=3`, `J02 k11=1`, `J03 k11=2`, exercising Blocks 1–4) plus `J04 (k11=0 T2m)` and `J05 (unsplit H_{3,6})`; switched `J10_P9_corr` to `useT2m=false`; added `J11_P3b_maxcut` `(14,7)(0,5,0)`, `J12_P9b_maxcl` `(30,8)(4,1,1)`, `J17_P6b_peak` `(15,8)(0,5,1)`, and `J06_P0_r12` `(13,12)(0,5,5)` (`L411–435`). | **RESOLVED** *(but `J06_P0_r12` `<N_CAKE>=300` has runner bug F1 below)* |
| **[m1]** | `leafIdD6` dependency inversion (`LeavesD6_Data` vs `EmitCore_D6`) | `leafIdD6` moved upstream into `CNFCore_D6` (`L23, L99, L301, L306, L308, L373, L388`). | **RESOLVED** |
| **[m2]** | `s11BridgeClausesD6` placement & `lightBaseCNF_sound` `hC6` signature | Exact concatenation order `lightBaseCNF ++ s11BridgeClausesD6 ++ c6CutClausesD6` pinned identically for Lean `cnfD6Gen` and Python `d6_serializer.py` (`L189–192`); `lightBaseCNF_sound` retains PR #152 signature while `s11BridgeClausesD6_sound` takes `hC6 : C6Free sw.G'` and composes in `cnfD6_sat_of_sorted` (`L203, L332`). | **RESOLVED** |
| **[m3]** | Misattributed PR #152 calibration rows in §4.1 | Replaced with exact `lean_cert_manifest.json` rows (`(14,8)(2,2,2)` `295.9 MB` vs `(14,8)(0,4,2)` `143.0 MB`; `(20,8)(2,2,2)` `135.0 MB` vs `(20,8)(0,3,3)` `108.0 MB`) and exact 180-leaf `R² = 0.9982` law (`L228–240`). | **RESOLVED** |
| **[m4]** | 5 spec/impl slips (`r12Light` `useT2m`, `(7,7)`, Stage 1, `HairyK5` `decide`, Phase 4 emit audit) | All 5 fixed: `r12Light` `useT2m := false` everywhere (`L153, L192, L198, L220`); `(7,6)` edge-infeasible vs `(7,7)` $K_7$ killed by `T1` (`L156`); Stage 1 split into `1a` (`114` cells) and `1b` (`112` cells, `L133–134`); `HairyK5_D6` mandates analytical `fin_cases a` on 10 pendant vertices (`L94, L335, L351`); Phase 4 checks every `EmitC6_D6_s<k>` shard symbol + 392-file 1-to-1 match (`L100, L272`). | **RESOLVED** |
| **[m5]** | Stale Mathlib `module` counts (`3,996/4,009`) & `run_low_d5.sh` `rc=75` claim | Updated to verified `8,241 / 8,311` (`99.16%`) pinned Mathlib `.lean` files (`0 / 1,398` non-`module` in closure, `0` public `import all` edges, `L289`) and `run_low_d6.sh` `MAXWAIT` `rc=75` (`L468`). | **RESOLVED** |

---

## (2) Policy Compliance Audit (User's Locked Lean Memory Policy)

User's locked policy (`BRIEF_D6REV.md` + `/workspace/research/LOG.md` `00:09` & `00:59`):
1. **`TOTAL VmRSS ≤ 1 GB` per Lean module** (`≤ 1,000 MB` in `PLAN_D6_v2.md`, stricter than `1,024 MiB`).
2. **`2000 MB` cap ONLY if planner + builder both agree** a module truly cannot go lower (1 job at a time, nothing else heavy, W=29 paused, log reason).
3. **`> 2 GB` goes back to the user.**

**Compliance Verdict:** **COMPLIANT IN STRUCTURE (after fixing F3 + minor instrumentation F4b):**
- Every module in the Primary design (`A0–A5` pure-`Init` `210–540 MB` `VmRSS`; `M1–M18` `module`+`--setup` Mathlib `755–955 MB` `VmRSS`) targets `TOTAL VmRSS ≤ 1,000 MB`, validated upfront by mandatory realistic ~300-LOC Gate 0A (`L476`).
- Fallback F3 (Legacy Design S1) is strictly demoted to a contingency requiring planner + builder mutual agreement under the `≤ 2000 MB` rule, and explicitly calls out that any module `> 2,000 MB` (including the upper edge of `F3-S2/S3/S4` and cold audit rebuilds of `OPathFreeD5`/`ProfileSortD5` at `2,176–2,190 MB`) **must go back to the user** (`L290, L295, L341, L353, L467, L479`).
- **Two important checks:**
  - **F3 (`public import` tactic leak, MAJOR):** Unless `M2 Core.Budget_A` and `M3 Core.Budget_B` use **private `import`** (not `public import`) for `Mathlib.Tactic.{Ring, Zify, Linarith}`, downstream modules `M4..M18` inherit `+87–107 MiB` of mapped tactic `.olean`s, endangering their `≤ 1,000 MB` `VmRSS` margin!
  - **F4b (`VmRSS` logging gap, MINOR):** [`leancap_candidate_v3.py:174`](file:///workspace/research/STRC6/tools/leancap_candidate_v3.py#L174) logs only `peak_anon_shmem` (not total `VmRSS`/`VmHWM`). The build driver must record `ru_maxrss` / `/proc/<pid>/status` `VmHWM` on **every** Lean compile across Phases 1A, 1C, 1D, and 4 (not only Gate 0A) to automatically enforce the `1,000 MB` / `2,000 MB` / `> 2 GB` thresholds.

---

## (3) Pilot Job List Executability Through the v2 Runner (`§6`, `J01..J18`)

Independently checked all 18 jobs (`J01..J05` SAT controls, `J06..J18` UNSAT LRAT + `cake_lpr_safe`), every `need_MB` value, the `R² = 0.9982` `cake_lpr` RSS projections, `/tmp/D6PILOT` disk totals, ordering, and CLI flags against `/workspace/tools/sms/cadical_sms/src/cadical.cpp`, `/workspace/tools/drat-trim/drat-trim.c`, `/workspace/tools/cake_lpr/cake_lpr_safe`, and `run_low_d6_candidate_v2.sh`:

1. **Tool paths & CLI flags — PASS:** All 4 binaries exist and are executable (`cadical`, `drat-trim`, `cake_lpr_safe`, `cake_lpr.bin`; `cake_lpr.sha256` `4/4 OK`). Verified in source: `cadical -q` still prints `s UNSATISFIABLE` (`cadical.cpp:898`) and returns `rc = 20` (`rc = 10` on SAT); `drat-trim ... -c` prints `s VERIFIED` (`drat-trim.c:1480-1481`); `cake_lpr_safe` returns `rc = 0` + `s VERIFIED UNSAT`; `run_low_d6_candidate_v2.sh` passes all exit codes (`0`, `10`, `20`, `75`) and command flags (`-q --lrat=true --binary=true -c`) through verbatim without option permutation.
2. **Ordering — PASS:**
   - `J01..J05` strictly ordered by base clauses (`4,848 → 9,364`) and est. RSS (`40 → 65 MB`).
   - `J06..J18` strictly monotonically non-decreasing in BOTH lower (`50 → 196 MB`) and upper (`56 → 277 MB`) est. `cake_lpr` RSS (independently re-verified from `11.41 + 1.97*(cl/1000) + 57.66*lrat_MiB`: all 13 rows match within `±2 MB`).
3. **`/tmp/D6PILOT` disk — PASS (minor `0.5 MiB` arithmetic nit F4c):**
   - Exact sums across all 18 jobs: `.cnf` = `0.81 MiB` (SAT) + `5.02 MiB` (UNSAT) = **`5.83 MiB`** (`L455` says `~5.3 MiB`); max single transient `.lrat` = **`4.2 MiB`** (immediately compressed & `rm -f`'d); cumulative `.lrat.xz` = **`15.16 MiB`** $\implies$ **peak `/tmp/D6PILOT` total = `~25.2 MiB`** (`< 30 MiB`, vs `117 GiB` free on `/tmp`; `0` large files on `/workspace`).
4. **`need_MB` values — FAIL ON 1 ROW (MAJOR Finding F1):**
   - `J01..J05` (`cadical` SAT, `need = 250–300`): valid `TINY=1` (`RLIMIT_AS = 450–500 MiB`, est. RSS `40–65 MB`). **OK.**
   - `J06` (`cadical` LRAT, `need = 250`) and `J07` (`cadical` LRAT, `need = 300`): valid `TINY=1` (`est. RSS 30–50 MB`). **OK.**
   - **`J06_P0_r12` (`cake_lpr_safe`, `need = 300`, `L423`): BUG (F1)!** `need = 300` hits `[ "$need" -le 300 ]` $\implies$ `TINY = 1` (`tinycap.py` `RLIMIT_AS = 500 MiB` + `memacct_v2.py 600`), directly contradicting `L403` (*"`need ≥ 301` runs under `memacct.py $((need+1500))` with `prlimit --as=4 GB`, allowing `cake_lpr_safe` to auto-size `--CML_HEAP_SIZE=2867 --CML_STACK_SIZE=614` cleanly"*), violating `RLCHK4`'s heavy-job `memacct.py` policy, and squeezing `cake_lpr_safe:16` into `--CML_HEAP_SIZE=350 --CML_STACK_SIZE=75` (`425 / 500 MiB` VA). **Fix:** Change `J06_P0_r12` `<N_CAKE>` from `300` to **`400`** (or `600`).
   - `J07..J18` (`N_DRAT = 400`, `N_LRAT = 400–600`, `N_CAKE = 600–1200`): all valid heavy-path `need_MB` (`memacct.py 1900..2700`, `prlimit --as=4 GB`; current box `effective_free ≈ 6,800–7,200 MB`, yielding cleanly to `rc = 75` under balloon inflation). **OK.**

---

## (4) Soundness Check of All New Additions in `PLAN_D6_v2.md`

- **73-cell / 392-leaf totals (`§2.1`):** Independently re-summed: `16 + 10 + 10 + 17 + 6 + 6 + 3 + 3 + 2 = 73` cells, `16 + 10 + 120 + 153 + 54 + 21 + 10 + 6 + 2 = 392` leaves, `4,616 + 1,450 + 10,300 + 5,600 = 21,966` raw cuts — exact match.
- **Lean `v4.33.1` `#print axioms` under `module` + `--setup` (omitting `.olean.private`):** Audited directly in [`Lean/Util/CollectAxioms.lean:120-154`](file:///home/box/.elan/toolchains/leanprover--lean4---v4.33.1/src/lean/Lean/Util/CollectAxioms.lean#L120-L154): Lean `v4.33.1` pre-computes exact transitive axioms into `exportedAxiomsExt` during `.olean` serialization (`beforeExportFn`), so `#print axioms` remains sound across `module` boundaries even without `.olean.private` (and Phase 4 cold rebuild in `/tmp/D6AUDIT` rules out forged `.olean` caches).
- **Dynamic sub-leaf cut splitting (`CutsD6_s<k>a`/`b` concatenated via `++`, `L277, L307`):** Sound — `extraCuts` is passed through `filter (validC6Tuple n)` and `c6CutClausesD6_sound`, and `EmitC6_D6_s<k>` imports `CutsD6_s<k>` (transitively loading `a`/`b`) to emit the exact same `cnfD6Gen p 6 21`.
- **Canonical clause order (`L189–192`), `S11` `hC6` soundness (`L203`), `r12Light` `useT2m=false` (`L220`), `HairyK5_D6` analytical `fin_cases a` (`L94`):** All mathematically sound; nothing newly introduced weakens the theorem or TCB.

---

## (5) Concrete Findings & Exact Fixes Required Before Execution

### MAJOR (3 exact spec fixes)

1. **[MAJOR — F1] Pilot job `J06_P0_r12` runs `$CAKE` (`cake_lpr_safe`) with `need_MB = 300` (`TINY = 1`), contradicting `L403` (`PLAN_D6_v2.md:423`).**
   - *Fix:* In `PLAN_D6_v2.md:423`, change `— / 250 / 300` to **`— / 250 / 400`** (or `— / 250 / 600`) so every `cake_lpr_safe` invocation uses the heavy `memacct.py` + `prlimit --as=4 GB` path (`need ≥ 301`).

2. **[MAJOR — F2] Dependency inversion between `A0 CNFSemantics_D6` and `A1 CNFCore_D6`, plus Fallback F3 orphaning (`PLAN_D6_v2.md:305–306, 373`).**
   - *Evidence:* `L305` places `atMostSeq, atLeastSeq, lexGeEnc, chainBlocks` + their iff soundness proofs (which require `CNF`, `evalCNF`, `ValidCNF`) in `A0 CNFSemantics_D6` (upstream of `A1` in `L373`, and *"dropped in Fallback F3"*), while `L306` places `Lit, Clause, CNF, evalLit/Clause/CNF, ValidLit/CNF` and `cnfGen` (which calls `atMostSeq/atLeastSeq/lexGeEnc`) in `A1 CNFCore_D6`. Neither order compiles as written, and dropping `A0` in Fallback F3 would break `A1`'s `cnfGen`.
   - *Fix:* Put **all** pure-`Init` computable definitions (`Lit, Clause, CNF, eval*, Valid*, atMostSeq, atLeastSeq, lexGeEnc, chainBlocks, eVar, cVar, baseTop, cpairs, coreClauses, cnfGen, ..., leafIdD6, cnfD6Gen, cnfD6_valid`) into **`CNFCore_D6`** (`~420` LOC, zero Mathlib, `VmRSS ≤ 330 MB`), and place **`CNFSemantics_D6`** (`~550` LOC pure-`Init` iff proofs ONLY, primary path only, cleanly droppable in Fallback F3) **strictly downstream** of `CNFCore_D6`:
     `CNFCore_D6 → CNFSemantics_D6 → Core.SortedWitness` (and `CutsD6_*` / `LeavesD6_Data` / `EmitC6_D6_*` import `CNFCore_D6` only).

3. **[MAJOR — F3] `L316` prescribes `public import` for all `M1–M18` modules, which leaks `Mathlib.Tactic.{Ring, Zify, Linarith}` from `M2`/`M3` into `M4..M18` (`PLAN_D6_v2.md:316, 321–322, 337, 366`).**
   - *Evidence:* Verified in pinned Mathlib (`SimpleGraph/Extremal/{TuranDensity,Zarankiewicz}.lean`, `VertexCover.lean`): proof-only tactic imports in `module` files MUST use **private `import Mathlib.Tactic.*`** (no `public`). If `Core.Budget_A`/`Core.Budget_B` follow `L316` literally and write `public import Mathlib.Tactic.{Ring, Zify, Linarith}`, every downstream module (`M4..M15, M17, M18`) transitively pulls `+87–107 MiB` of tactic `.olean`s, invalidating `M4..M18`'s `558–563 MiB` disk table and pushing `SoundnessC6_D6_Mathlib` back to `~670 MiB` (endangering `TOTAL VmRSS ≤ 1 GB`).
   - *Fix:* Amend `L316` and `§5.3` to mandate **private `import`** (NOT `public import`) for all proof-only tactic imports (`Mathlib.Tactic.{Ring, Zify, Linarith, IntervalCases}`) inside `Core.Budget_A`/`Core.Budget_B` (and anywhere else tactics are used only in proof bodies).

### MINOR (4 small operational/doc updates)

4. **[MINOR — F4a] Gate 0R target (`L18, L397, L475`):** Update Gate 0R to promote `STRC6/d6sat/run_low_d6_candidate_v2.sh` with the verified 4-line hardening diff in [`RUNNER_REVIEW2.md`](file:///workspace/research/STRC6/d6sat/RUNNER_REVIEW2.md) §5 (`trap ''`, `^(0|[1-9][0-9]*)$`, `set +m`, `-"$JP" "$JP"`, 0-arg `rc=2`) + `chmod 0755`.
5. **[MINOR — F4b] All-phase `VmRSS` (`VmHWM`) instrumentation (`L260, L262, L272, L476`):** Because `leancap_candidate_v3.py:174` logs only `peak_anon_shmem`, instruct the Phase 1A/1C/1D/4 build driver to record `ru_maxrss` / `/proc/<pid>/status` `VmHWM` on **every** Lean compile (not only Gate 0A) to automatically enforce `TOTAL VmRSS ≤ 1,000 MB` (and log the full `LOG.md` `00:09` conditions — 1 job, nothing else heavy, W=29 paused, planner+builder rationale — if a `≤ 2,000 MB` exception is ever requested).
6. **[MINOR — F4c] Pilot minor nits (`L407, L447, L455`):** Run `pilot_gen.py` via `$RUN 250 python3 -B ...`; redirect `L447` stdout (`> $DIR/lrat/<ID>.cad.out`) if checking `"s UNSATISFIABLE"` from shell; update `L455` `.cnf` sum from `~5.3 MiB` to `~5.8 MiB` (`5.83 MiB`; peak total remains `~25.2 MiB < 30 MiB`).
7. **[MINOR — F4d] Primary ASCII DAG (`L381–383`):** Draw `BridgeD6_Clauses` depending on `ProfileSortD6_Stage3 + Core.SortedWitness + CNFCore_D6` (rather than under `ReduceD6`), with `LeavesD6_Cov` joining `LeavesD6_Data + BridgeD6_Main + ReduceD6` (matching Table §5.2 `L331–334`).

---

Plan: READY-AFTER-FIXES
