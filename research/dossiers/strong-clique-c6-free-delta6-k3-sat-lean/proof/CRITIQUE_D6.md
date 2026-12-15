# Adversarial Critique (`STRC6/d6sat/CRITIQUE_D6.md`): Delta = 6 SAT Certification Plan (`PLAN_D6.md`)

- **Date:** 2026-11-30 (PST)
- **Reviewer Role:** Fresh, independent, adversarial critique (`BRIEF_D6CRIT2.md`).
- **Target Reviewed:** [`STRC6/d6sat/PLAN_D6.md`](file:///workspace/research/STRC6/d6sat/PLAN_D6.md) (SHA-256 verified below).
- **Rules & Method:** Strictly read-only outside this file (`+.sha256`) and scratch checks in `/tmp/d6crit2/` (PySAT/Python under `nice -n 19`, `timeout 300`, `ulimit -v 1500000`; zero `lean`, zero LRAT, zero `cake_lpr`, zero installs/deletions outside `/tmp/d6crit2/`, zero web/git/sends). All mathematical, logical, encoding, Lean-toolchain, memory, and disk claims are re-derived from primary sources rather than trusted from `/tmp/d6plan/`.

*(Incremental log: sections appended as each item of `BRIEF_D6CRIT2.md` is independently verified.)*

---

## (1) Soundness of the Certification Chain, 392-Leaf Cover, and New Encodings

- **Target hash verified:** `PLAN_D6.md` SHA-256 = `4c5663703c0a4ecf5fa698ec2e4538a7eb13383e1994cca1eba51d561eaf2e43` (`OK`).
- **Independent verification scripts run (strictly in `/tmp/d6crit2/`, `nice -n 19`, `timeout 300`, `ulimit -v 1500000`, PySAT only, zero LRAT/cake_lpr):**
  - `/tmp/d6crit2/check_item1_math.py`: re-derived Stage 0..3b+ cell/leaf tables from `lemma4_O_bound`, `profiles6`, `S11` 4-block soundness/completeness, adversarial CEGAR-SAT verification of `(e2)` & `(e2-r9)`, and `HairyK5_D6` brute-force verification.
  - `/tmp/d6crit2/check_item1_encodings.py`: non-vacuity SAT controls exercising `S11` Blocks 1–4 (`k11 = 1, 2, 3`) and `T2m` (`k11 = 0`), plus full 392-leaf empty-clause / literal-range structural audit.

### 1.1 End-to-End Logical Chain & TCB Boundary

Audited line-by-line against PR #152's verified Lean chain ([`SoundnessC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/SoundnessC6_D5.lean), [`BridgeD5.lean`](file:///workspace/research/STRC6/d5_batch/BridgeD5.lean), [`CNFC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/CNFC6_D5.lean), [`LeavesD5.lean`](file:///workspace/research/STRC6/d5_batch/LeavesD5.lean), [`EmitC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/EmitC6_D5.lean), [`AUDIT.md`](file:///workspace/research/STRC6/d5_batch/AUDIT.md)) and upstream generic theorems ([`v2_B4/l149/Reduction.lean`](file:///workspace/research/STRC6/v2_B4/l149/Reduction.lean), [`Lemmas6.lean`](file:///workspace/research/STRC6/v2_B4/l149/Lemmas6.lean), [`CNF.lean`](file:///workspace/research/STRC6/v2_B4/l149/CNF.lean), [`Soundness.lean`](file:///workspace/research/STRC6/v2_B4/l149/Soundness.lean), [`d5_lemmas/BoundsD5.lean`](file:///workspace/research/STRC6/d5_lemmas/BoundsD5.lean), [`OPathFreeD5.lean`](file:///workspace/research/STRC6/d5_lemmas/OPathFreeD5.lean), [`Swap01D5.lean`](file:///workspace/research/STRC6/d5_lemmas/Swap01D5.lean), [`ProfileSortD5.lean`](file:///workspace/research/STRC6/d5_lemmas/ProfileSortD5.lean)):

- **Implication fidelity: SOUND.** Every upstream link (`strong_clique_reduction6_c6`, `reduced_regular_at_two_delta`, `orientAnchorDeg`, `no_P3_in_O_of_c6Free`, `c6free_deg_O_le_one`, `sort_stage1_inv`, `sort_stage3_inv`, `sorted_witness_sat_cnfGen_base`, `c6CutClausesD5_sound`, `profileUnitClausesD5_sound`, `b1ZeroClausesD5_sound`, `strongAdj_of_lineGraph_edist_le_two`, `c6Free_of_no_isCycle6`) is genuinely parametric in `{Δ T : ℕ}` (or adapts directly from `5, 16` to `6, 21`). The Lean theorem `c6free_strong_clique_bound_deg6_mathlib` implies the target bound `C.card ≤ 20` on all finite simple graphs on `Fin N` (equivalent to arbitrary `[Fintype V]` via `Fintype.equivFin V`) conditional on `hUNSAT : ∀ p ∈ leavesD6List, ∀ σ, evalCNF σ (cnfD6 p) = false`.
- **TCB boundary: SOUND & EXPLICIT.** Identical to PR #152 `AUDIT.md` Condition C1: Lean `v4.33.1` kernel (`⊆ {propext, Classical.choice, Quot.sound}`) + `#eval` DIMACS emission directly on `cnfD6Gen p 6 21` (backed by `cnfD6List_valid` + 392/392 byte-identity + 0 empty clauses) + HOL4/CakeML-verified `cake_lpr` (`rc == 0` AND `stdout.strip().endswith("s VERIFIED UNSAT")`). CaDiCaL and `drat-trim` remain strictly outside the TCB.
- **Unconditional sharpness witness (`HairyK5_D6`): SOUND.** Independently verified in `/tmp/d6crit2/check_item1_math.py`: `n = 15`, `|E| = |C| = 20`, degree sequence `[1×10, 6×5]`, strong clique `True`, full DFS `C6`-free `True`. *(Note: do NOT port `HairyK5.lean:94-96`'s `∀ a b c : Fin 10, ... := by decide` to `Fin 15`, which checks $15^3 = 3,375$ tuples > `LEAN_LOWMEM.md`'s 2,000-node limit; prove core membership analytically by `fin_cases a` on the 10 pendant vertices.)*

### 1.2 Independent Re-Derivation of Cell Bounds & 392-Leaf Cover

Re-derived completely from scratch in `/tmp/d6crit2/check_item1_math.py` and `/tmp/d6crit2/check_item1_encodings.py`:

- **Stage 0 (`lemma4_bounds_6_21`):** `2 ≤ r0 ≤ 12`, `21 ≤ 6(r0 - 2) + 1 ⇒ r0 ≥ 6`, `42 ≤ 6 n' ⇒ n' ≥ 7`, `r0 ≤ n'`. Exhaustive check over `(a_S, s_S, x, k)` satisfying `a_S + s_S ≤ 6 r0 - 32`, `b_all + 2 a_S + s_S ≤ 5(r0 - 2)`, `x ≤ min(4, a_S)`, `1 ≤ k ≤ 6`, `|O| ≤ min(⌊b_all / k⌋, 7 + 3(x + k))` yields exact `maxO = {6:16, 7:19, 8:22, 9:22, 10:22, 11:22, 12:22}` and **`maxN = {6:22, 7:26, 8:30, 9:31, 10:32, 11:33, 12:34}` = `151` cells**, matching `PLAN_D6.md` exactly.
- **`profiles6(r0)`:** Counts `9, 12, 9, 6, 4, 2, 1` (`43` total profiles for `r0 = 6..12`), exact match.
- **Stage 3b+ cover (`r0 = 7` split at `n = 12..21`):**
  - `r0 = 6` (`n = 7..22`, unsplit): `16` cells / `16` leaves.
  - `r0 = 7` (`n = 7..11, 22..26` unsplit; `n = 12..21` split × 12): `20` cells / `10 + 120 = 130` leaves.
  - `r0 = 8` (`n = 8..30`, split × 9): `23` cells / `207` leaves.
  - `r0 = 9` (`n = 9..14`, per-profile caps `5, 4, 3, 2, 1, 0`): `6` cells / `6+5+4+3+2+1 = 21` leaves.
  - `r0 = 10` (`n = 10..12`, caps `2, 2, 2, 0`): `3` cells / `3+3+3+1 = 10` leaves.
  - `r0 = 11` (`n = 11..13`, caps `2, 2`): `3` cells / `6` leaves.
  - `r0 = 12` (`n = 12..13`, `r12Light`, cap `1`): `2` cells / `2` leaves.
  - **Total: `73` cells / `392` leaves — COMPLETE (zero uncovered `(n', r0, k11, k10, k01)` tuples).**
- **392-leaf structural DIMACS audit:** `0` empty clauses (`atLeastSeq` gets `|cpairs(7,6)| = 21 ≥ 21` and `|cpairs(7,7)| = 21 ≥ 21`), `0` out-of-range/zero literals across all `6,184,341` base clauses; exact max vars `12,265` (`(30, 8)(0,3,3)`) and max clauses `52,081` (`(30, 8)(4,1,1)` with `useT2m=false`), matching `PLAN_D6.md`.

### 1.3 Adversarial Audit of New Encodings & Lemmas (`not2a`, `T2m`, `S11`, `(e1)`, `(e2)`, `(e2-r9)`)

No clause in any new encoding or lemma excludes a genuine `C6`-free counterexample:

1. **`not2a`:** Strictly omits `T2a` clauses from `c6CutClauses` $\implies$ strictly weaker CNF $\implies$ **SOUND**.
2. **`T2m` & selective `T2m` (`useT2m := (k11 == 0 ∧ n ≤ 24)`):** Every emitted tuple `(z, a, o1, c, o2, b)` has $z \in \{0,1\}$, $a < b \in N_z \subseteq S$, $c \in S \setminus \{a, b\}$, $o_1 \neq o_2 \in O$ — 6 pairwise distinct vertices `< n` passing `validC6Tuple n` and blocking a genuine simple $C_6$ (`c6CutClausesD6_sound`). Setting `useT2m = false` drops clauses $\implies$ strictly weaker $\implies$ **SOUND**.
3. **`S11` clean 4-block binary clauses (`s11BridgeClausesD6`):** Verified independently across all `43/43` profiles of `r0 = 6..12` in `/tmp/d6crit2/check_item1_math.py`: the 4 disjoint blocks (`k11≥1: S10×S01`, `k11≥2: S10×S11, S01×S11`, `k11≥3: orderedPairs(S11)`) produce `0` duplicate clauses, match exact ground-truth $0 - s^* - 1 - b' - o - a' - 0$ existence 1-to-1, and every clause yields an explicit valid simple $C_6$ $\implies$ **SOUND**.
4. **`(e1)` (`no_P3_in_O_of_c6Free` at `r0 ≥ Δ + 3 = 9`):** Verified in [`OPathFreeD5.lean:417-762`](file:///workspace/research/STRC6/d5_lemmas/OPathFreeD5.lean#L417-L762): `c6free_O_edge_dichotomy`, `c6free_O_P3_unique_nbr`, `no_P3_in_O_of_c6Free`, and `c6free_deg_O_le_one` are ALREADY formally proved in Lean for arbitrary `{Δ T : ℕ}` with `hr₀ : Δ + 3 ≤ w.r₀` $\implies$ **SOUND**.
5. **`(e2)` (`r0 ∈ {10, 11, 12}`) & `(e2-r9)` (`r0 = 9` exact per-profile caps `5, 4, 3, 2, 1, 0`):**
   - **Analytical audit:** Every step of §3.5 (`(e2-i)`, `(e2-ii)`, Steps 1–3) and §3.6 (Part 1 matched-edge disjointness via `reduced_defect_inequality` + `w.houtside_to_S` and `|O_match| ≤ 2` via `2×2` matching $\to C_6$; Part 2 all 6 profiles) was checked line-by-line with zero gaps.
   - **Independent adversarial SAT audit (`/tmp/d6crit2/check_item1_math.py` §6):** Directly encoded the `{0,1} ∪ S ∪ O` graph under ONLY the strictly weaker hypotheses `(e1) deg_O ≤ 1` + `r0 - 6 ≤ deg(o) ≤ 6` + `C6Free` + weaker `houtside_to_S` defect (`(6 - deg(o)) + |N(s)∩N(o)∩O| ≤ 12 - r0`, omitting `deg(s) ≤ 6` and all clique/strong-adjacency constraints). Result across all **13/13** profiles of `r0 = 9..12`:
     - **`|O| = cap + 1`: UNSAT on 13/13 profiles** (confirming zero counterexamples can violate any `(e2)` or `(e2-r9)` bound).
     - **`|O| = cap`: SAT on 13/13 profiles** (confirming all 13 caps are exact/tight under these hypotheses).
     - **Necessity of defect lemma at `r0 = 9`:** Disabling `enforce_defect` makes `|O| = cap + 1` **SAT** on 5/6 profiles of `r0 = 9` (`(0,4,3)`..`(2,3,2)`), confirming that `reduced_defect_inequality` + `w.houtside_to_S` is genuinely essential in §3.6 Part 1.
6. **Non-vacuity SAT control gap caught (fixed in our check):** `PLAN_D6.md`'s pilot only ran `k11 = 0` (`P1_CTRL`) and `unsplit` (`E13_CTRL_unspl`), leaving `S11` Blocks 1–4 completely unexercised on any SAT witness. Our `/tmp/d6crit2/check_item1_encodings.py` verified 5 non-vacuity SAT controls covering `k11 = 0, 1, 2, 3` (`CTRL_k11_1_S11_B1`, `CTRL_k11_2_S11_B123`, `CTRL_k11_3_S11_B1234`, `CTRL_k11_0_T2m`, `CTRL_k11_0_r8_T2m`), all `SAT_VERIFIED`.

### 1.4 Soundness / Specification Defects Identified in Item 1

- **[MAJOR] M1 — Circular module dependency in `PLAN_D6.md` §5.2 (`E2Bounds_D6` vs `ProfileSortD6_Stage3`):** §3.5 (`L254`) and §3.6 (`L278`) state `e2_O_bounds_d6` and `e2_r9_profile_bounds_d6` on `ProfileSortedWitness 6 21` (defined in Module #34 `ProfileSortD6_Stage3`), yet Table §5.2 places `E2Helpers_D6`/`E2Bounds_D6` at #31–#32 BEFORE #33–#34 and puts `c6free_d6_reduce_and_sort_unordered` (which consumes `E2Bounds_D6`) inside #34 `ProfileSortD6_Stage3` — a cyclic import. *Fix:* State `E2Helpers_D6`/`E2Bounds_D6` on plain `ReducedWitness` (using `S11_set/S10_set/S01_set` + `(S01_set w).card ≤ (S10_set w).card`, matching `OPathFreeD5.lean`), OR move `c6free_d6_reduce_and_sort_unordered` to a module strictly downstream of both `ProfileSort` and `E2Bounds_D6`.
- **[MINOR] m1 — `leafIdD6` dependency inversion in §5.2 (`L384-385`):** `LeavesD6_Data` (#13) claims to prove pairwise distinctness of `leafIdD6`, which is defined downstream in `EmitCore_D6` (#14). *Fix:* Define `leafIdD6` in `CNFCore_D6` (or `LeavesD6_Data`).
- **[MINOR] m2 — Underspecified `s11BridgeClausesD6` placement & `lightBaseCNF_sound` signature:** In `BridgeD5.lean:234`, `lightBaseCNF_sound` does not take `hC6`, whereas `s11BridgeClausesD6_sound` requires `C6Free sw.G'`. Also `PLAN_D6.md:73` lists `S11` before `T1/T2b/T2m` while `/tmp/d6plan/pilot_10leaves.py:108` appends `S11` *after* `T2m`. *Fix:* Append `s11BridgeClausesD6` in `cnfD6Gen` right after `lightBaseCNF` (before `c6CutClauses`) and mirror that exact order in `d6_serializer.py`.
- **[MINOR] m3 — Minor spec inconsistencies & `HairyK5_D6` `decide` hazard:**
  1. `r12Light` `useT2m` is `true` at `L225` vs `false` at `L296` (both emit `[]` for `n ≤ 13`, but must be pinned identically in Lean & Python).
  2. `L150` falsely says `(7, 7)` is "edge-infeasible since $\binom{7}{2} - 2(7 - r_0) \le 21$" (at `(7, 7)`, $\binom{7}{2} = 21$ is edge-feasible via $K_7$ and killed by `T1` $C_6$ cuts, not edge count).
  3. `L126` Stage 1 row claims `112` cells (`r0 = 12: maxN = 20`) from `(e1)` alone; pure `(e1)` (`deg_S ≥ 5`, `b_all ≤ 50`) gives `maxN = 22` (`114` cells), and `maxN = 20` additionally needs `E(G'[O]) = ∅` (does not affect Stage 2/3/3b+).
  4. `HairyK5_D6_Core` must prove degree-`≥ 2 ⇒ core` analytically (`fin_cases a`), NOT via `Fin 15` triple `decide` ($3,375$ tuples).
  5. Phase 0 / Phase 3 must add SAT non-vacuity controls for `k11 ∈ {1, 2, 3}` (exercising `S11` Blocks 1–4), not only `k11 = 0`.
  6. Because the 10 `EmitC6_D6_<shard>` files are standalone `#eval` entrypoints, Lean `rfl` checks `leavesD6List = leavesD6_r6 ++ ... ++ leavesD6_r10_12` only inside `LeavesD6_Data`; the audit must additionally check that each `EmitC6_D6_<shard>` invokes `emitShardD6 leavesD6_<shard>` and that the emitted directory contains the exact 392 distinct `leafIdD6` filenames matching `leavesD6List` 1-to-1.

---

## (2) Memory Audit: PR #152 Metric Resolution, `module` + `--setup` Source Verification, Pure-`Init` Faithfulness, and Simplest Policy-Compliant Design

### 2.1 Settling the Metric: PR #152's `~1.95 GB` Was Total `VmRSS` (78%–88% Clean `RssFile`), NOT Anonymous Memory

Primary records settle this unambiguously:

1. **How PR #152 measured `~1.90–1.95 GB`:** [`d5_batch/d5_harness.py:125,135`](file:///workspace/research/STRC6/d5_batch/d5_harness.py#L125-L135) records `os.wait4(proc.pid, 0)` → `rusage.ru_maxrss / 1024.0`, which on Linux is peak **total `VmRSS = RssAnon + RssFile`** (not anonymous heap). Thus `EmitC6_D5` (`1,904 MB`, [`BATCH_REPORT.md:37`](file:///workspace/research/STRC6/d5_batch/BATCH_REPORT.md#L37)), `SoundnessC6_D5` (`1,922 MB`, [`AUDIT.md:141`](file:///workspace/research/STRC6/d5_batch/AUDIT.md#L141)), `BridgeD5` (`1,953 MB`, `AUDIT.md:132`), and even the 19-line `CutsD5_r10` (`1,895 MB`, `AUDIT.md:138`) all include the full file-backed `.olean`/`.olean.private`/`.ir` mapping floor.
2. **File-backed vs. anonymous breakdown ([`LEAN_LOWMEM.md §1`](file:///workspace/research/STRC6/LEAN_LOWMEM.md#L50-L115)):** Binary disassembly of `libleanshared.so` (`0x96af2a2–0x96af2c0`, `0x9704664–0x97046f2`), a header audit of all `13,462` mapped files (`2,126.7 MiB`, `0` base-address overlaps), and a live Linux `6.12.113+` kernel probe prove that `100%` of imported `.olean*`/`.ir*` files take Lean's zero-write `MAP_PRIVATE | MAP_FIXED_NOREPLACE` fast path with **zero COW dirtying**. Consequently **`~1,500–1,700 MiB` (`78%–88%`) is clean reclaimable page cache (`RssFile`)** (`Private_Clean`/`Shared_Clean`), which Linux reclaims without swap and barely charges against `MemAvailable` (`-6.5 MiB` for `+84.9 MiB` faulted `.olean`s in `LEAN_LOWMEM.md:77`).
3. **What the v3 memory gate and OOM risk actually measure:** Both [`sched/memacct_lean_candidate_v3.py`](file:///workspace/research/sched/memacct_lean_candidate_v3.py) (admitting `100 ≤ need_anon ≤ 1000` against `MemAvailable - reserved_v2`) and [`STRC6/tools/leancap_candidate_v3.py:92-98,148-149`](file:///workspace/research/STRC6/tools/leancap_candidate_v3.py#L92-L98) (hard-killing at `sum(RssAnon + RssShmem) > need + 150 MB`) measure **non-reclaimable anonymous + shmem RAM (`RssAnon + RssShmem`)** — the exact quantity that drives OOM risk on `SwapTotal = 0`.
4. **Live empirical proof from `493` successful Mathlib-importing Lean builds in [`STRC6/run_low_lean.log`](file:///workspace/research/STRC6/run_low_lean.log):**
   - Parsed all `738` `LEAN_END` records (`493` with `rc = 0`, all compiled in **legacy non-`module` mode** via `run_low_lean_candidate_v3.sh 600`):
     - `CCKP43` (`86` builds): `154–265 MB` `peak_anon_shmem`
     - `LD3` (`81` builds): `139–262 MB`
     - `LD10` (`39` builds): `139–248 MB`
     - `LD7` (`130` builds): `136–319 MB` (note `LD7/Main.lean` importing `CCKP43 + LD3 + LD10 + LD8 + LD7` + Mathlib `LineGraph`/`Metric` peaked at **`139 MB`**!)
     - `LD8` (`121` builds): `135–516 MB` (`CaseU4_Algebra_D8` max `516 MB`)
   - **Overall across all `493` `rc = 0` builds:** `min = 120 MB`, **`median = 184 MB`**, **`p95 = 263 MB`**, **`max = 516 MB`** — every single one far below `1,000 MB`!

**Metric Conclusion:** PR #152's `~1.95 GB` figures were **total `VmRSS`** (`ru_maxrss`), NOT `RssAnon`. Under the actual gate/OOM metric (`RssAnon + RssShmem`), even legacy-import Mathlib builds stay at `~140–350 MB` (never approaching `1,000 MB`). Under literal total `VmRSS`, legacy Mathlib imports hit an irreducible `~1.75–2.05 GB` `RssFile` floor (`~1,895 MB` even for a 19-line file).

### 2.2 Verification of `module` + `--setup` in Lean `v4.33.1` & Pinned Mathlib (Exact `file:line`)

Audited directly against Lean `v4.33.1` sources (`/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/src/lean/`) and pinned Mathlib (`/workspace/conjectures/formal-conjectures/.lake/packages/mathlib/`):

1. **The `module` + `--setup` lever IS REAL:**
   - `--setup=file` CLI option & JSON loader: [`Lean/Shell.lean:171,431-432,540-554`](file:///home/box/.elan/toolchains/leanprover--lean4---v4.33.1/src/lean/Lean/Shell.lean#L540-L554), [`Lean/Setup.lean:69-109,188-219`](file:///home/box/.elan/toolchains/leanprover--lean4---v4.33.1/src/lean/Lean/Setup.lean#L69-L109), [`Lean/Elab/Frontend.lean:281,294-307`](file:///home/box/.elan/toolchains/leanprover--lean4---v4.33.1/src/lean/Lean/Elab/Frontend.lean#L294-L307).
   - `module` header lowers import level to `OLeanLevel.exported`: [`Lean/Elab/Import.lean:147-158`](file:///home/box/.elan/toolchains/leanprover--lean4---v4.33.1/src/lean/Lean/Elab/Import.lean#L147-L158).
   - Why `--setup` is required (not just `module` alone): without `--setup`, [`Lean/Environment.lean:2078-2091`](file:///home/box/.elan/toolchains/leanprover--lean4---v4.33.1/src/lean/Lean/Environment.lean#L2078-L2091) (`readModuleDataPartsOfMod`) opportunistically mmaps all 3 parts (`.olean`, `.olean.server`, `.olean.private`). WITH `--setup` (`importArts`), [`Lean/Environment.lean:2231-2246`](file:///home/box/.elan/toolchains/leanprover--lean4---v4.33.1/src/lean/Lean/Environment.lean#L2231-L2246) calls `ImportArtifacts.oleanParts` (`Setup.lean:95-106`), mapping **only** `[olean]` when `oleanServer`/`oleanPrivate` are omitted (and `[irSig, ir]` only when `needsIR` holds, `Environment.lean:2222-2223`).
   - Compiling a `module` file with `-o` emits all 5 parts automatically: [`Lean/Elab/Frontend.lean:385`](file:///home/box/.elan/toolchains/leanprover--lean4---v4.33.1/src/lean/Lean/Elab/Frontend.lean#L385), [`Lean/Environment.lean:1901-1915`](file:///home/box/.elan/toolchains/leanprover--lean4---v4.33.1/src/lean/Lean/Environment.lean#L1901-L1915).
   - Non-`module` local `.olean` rejection confirmed at [`Lean/Environment.lean:2115-2119`](file:///home/box/.elan/toolchains/leanprover--lean4---v4.33.1/src/lean/Lean/Environment.lean#L2115-L2119) (`"cannot import non-\`module\` ... from \`module\`"`).
   - **Pinned Mathlib readiness:** Scanned all `8,311` Mathlib `.lean` files: **`8,241 / 8,311` (`99.16%`)** use `module` (`8,312 / 8,322` built `.olean`s have `.olean.private` + `.ir`; `batteries` `192/192`, `Qq` `14/14`, `aesop` `132/132`, Lean `2,483/2,485`). All required headers are `module` (`SimpleGraph/Basic.lean:6`, `Finite.lean:6`, `DegreeSum.lean:6`, `LineGraph.lean:6`, `Metric.lean:6`, `Connectivity/Connected.lean:6`, `Sym2.lean:6`, `Finset/Card.lean:6`, `Fintype/Card.lean:6`, `Tactic/Ring.lean:1`, `Linarith.lean:6`, `Zify.lean:6`), with **`0 / 1,398`** non-`module` files in the transitive Mathlib closure and **`0`** public `import all` edges.
   - **Independent disk-size verification (`/tmp/d6crit2/check_item2_memory.py`):** Confirmed `~3×` mapped-disk drop: `Init` `370.8 → 112.1 MiB`; `SimpleGraph.{Basic,Finite,DegreeSum} + Sym2 + Finset.Card + Fintype.Card` `1,626 → 558 MiB` (`+Ring/Zify/Linarith`: `1,907 → 645 MiB`); `+LineGraph + Metric`: `1,645 → 563 MiB` (or `~670 MiB` with full tactics).

2. **Three `module` + `--setup` pitfalls omitted by `PLAN_D6.md`:**
   - **Pitfall A (`@[expose] public section` missing in `PLAN_D6.md:362`):** In `module` mode, `public def` hides its body unless marked `@[expose]` ([`Lean/Elab/DeclModifiers.lean:85-109`](file:///home/box/.elan/toolchains/leanprover--lean4---v4.33.1/src/lean/Lean/Elab/DeclModifiers.lean#L85-L109); cf. [`SimpleGraph/LineGraph.lean:18`](file:///workspace/conjectures/formal-conjectures/.lake/packages/mathlib/Mathlib/Combinatorics/SimpleGraph/LineGraph.lean#L18)). Without `@[expose]`, downstream `rfl`/`unfold`/`simp` on `cnfD6Gen`, `leavesD6List`, `eVar`, `S_set`, etc. fails.
   - **Pitfall B (`#eval` in `module` mode requires `meta import` or non-`module` root):** Per [`Lean/Environment.lean:2150-2197,2522-2539`](file:///home/box/.elan/toolchains/leanprover--lean4---v4.33.1/src/lean/Lean/Environment.lean#L2150-L2197), plain `import` in a `module` sets `needsIRTrans = false` (`irPhases = .runtime`), so `#eval emitShardD6 ...` fails unless `EmitC6_D6_<shard>` uses `meta import` (or is kept a plain non-`module` pure-`Init` file, which already stays `≤ 480 MB` `VmRSS` with zero `--setup` boilerplate!).
   - **Pitfall C (`VmRSS` razor-edge risk on 400-LOC Mathlib proof modules & weak Gate 0A):** Adding `~560–670 MiB` mapped `.olean+.ir` (85–95% faulted = `~500–620 MiB`) + `~80–110 MiB` `libleanshared.so` (`LEAN_LOWMEM.md:109`) + `~200–280 MiB` `RssAnon` on a 380–440 LOC proof module (`Core.SortedWitness`, `Core.OPathFree`, `E2Bounds_D6`, `ProfileSortD6_*`) puts total `VmRSS` at **`~800–1,020 MiB` (`~840–1,070 MB` decimal)** — right at or slightly over `1,000 MB`! Gate 0A (`PLAN_D6.md:464`) only compiles a 5-line file and therefore does NOT measure the `+60–120 MB` elaboration `RssAnon` of a 400-LOC proof module.

### 2.3 Faithfulness & Effort of the Pure-`Init` Port of CNF/Cut/Emit

- **Definitions are 100% faithful:** Every computable definition in [`v2_B4/l149/CNF.lean`](file:///workspace/research/STRC6/v2_B4/l149/CNF.lean) (`Lit`, `Clause`, `CNF`, `evalLit/Clause/CNF`, `ValidLit/CNF`, `countTrue`, `atMostSeq`, `atLeastSeq`, `lexGeEnc`, `chainBlocks`, `eVar`, `cVar`, `eLit`, `cLit`, `baseTop`, `cpairs`, `orderedPairs`, `coreClauses`, `degLits`, `cnfGen`), [`v2_B4/CNFC6.lean`](file:///workspace/research/STRC6/v2_B4/CNFC6.lean), and [`d5_batch/CNFC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/CNFC6_D5.lean) uses ONLY Lean `Init` types (`ℕ`, `ℤ`, `Bool`, `List`, `Prod`, `Option`). They port character-for-character with zero semantic drift.
- **Hidden effort understated in `PLAN_D6.md:352,381`:** `PLAN_D6.md` claims `v2_B4/l149/CNF.lean` imported `Mathlib.Tactic.Ring` "solely for four 1-line `Nat` equalities" and estimates `CNFSemantics_D6` at `420` LOC. In reality, `v2_B4/l149/CNF.lean` is **`1,608` LOC** and uses **`168` Mathlib tactic/lemma occurrences** (`rcases`, `obtain`, `simpa`, `split_ifs`, `by_contra`, `lt_trichotomy`, `le_trans`, `lt_of_lt_of_le`, `le_rfl`, `ring`, `ring_nf`) pulled transitively by `Mathlib.Tactic.Ring`! Rewriting the forward soundness proofs in pure `Init` (replacing `rcases`/`split_ifs`/`simpa` with `match`/`split`/`simp`) is feasible (~550–700 LOC), **but completely unnecessary under Design S1 below** (where only the ~180-LOC computable definitions + ~120-LOC `ValidCNF` proofs live in pure `Init`, and a ~40-LOC `rfl`/induction bridge `CNFBridge_D6` proves `D6SAT.cnfGen = Erdos149.cnfGen` to reuse frozen `v2_B4/l149/CNF.lean` + `Soundness.lean` verbatim!).
- **Missing bridge in `PLAN_D6.md` Fallback F3 (`L374, L455`):** In Fallback F3 (keeping pure-`Init` `CNFCore_D6` while importing frozen `v2_B4/l149/Soundness.lean`), `Soundness.sorted_witness_sat_cnfGen_base` proves satisfaction of **`v2_B4/l149/CNF.lean`'s `Erdos149.cnfGen`**, NOT pure-`Init` `D6SAT.cnfGen` (which cannot import `v2_B4/l149/CNF.lean` without dragging in Mathlib). `PLAN_D6.md` omits the mandatory `~40`-LOC equality bridge (`D6SAT.cnfGen = Erdos149.cnfGen`, `D6SAT.evalCNF = Erdos149.evalCNF`, distinct namespaces to prevent collision).

### 2.4 Per-Module `RssAnon` and `VmRSS` Estimates (All 40 Planned Modules in `PLAN_D6.md` §5.2)

*(Calibrated against `493` live `run_low_lean.log` `RssAnon+Shmem` measurements, `25` PR #152 `AUDIT.md` `VmRSS` measurements, `LEAN_LOWMEM.md:94` OLS regression `R² = 0.955`, and `/tmp/d6crit2/check_item2_memory.py`. Ranges reflect realistic elaboration variance.)*

| # | Planned Module (`PLAN_D6.md` §5.2) | Tier | Est. `RssAnon+Shmem` | Est. `VmRSS` (`module`+`--setup`) | Est. `VmRSS` (Legacy non-`module`) |
|---:|---|---|---:|---:|---:|
| 1 | `CNFSemantics_D6` *(actual ~550–700 LOC if full pure-`Init` proofs)* | `Init` | `100–160 MB` | `230–310 MB` | `420–510 MB` |
| 2 | `CNFCore_D6` | `Init` | `110–170 MB` | `240–320 MB` | `430–520 MB` |
| 3–12 | `CutsD6_{r6,r7u,r7a,r7b,r8a..d,r9,r10_12}` (10 shards, `≤ 450` cuts) | `Init` | `80–160 MB` | `210–310 MB` | `390–510 MB` |
| 13 | `LeavesD6_Data` | `Init` | `120–180 MB` | `250–330 MB` | `440–530 MB` |
| 14 | `EmitCore_D6` | `Init` | `80–120 MB` | `200–270 MB` | `380–460 MB` |
| 15–24 | `EmitC6_D6_<shard>` (10 emitters, `≤ 60` leaves/run) | `Init` | `110–210 MB` | `240–360 MB` *(needs `meta`)* | `410–540 MB` *(no `--setup`)* |
| 25 | `Core.Reduction` | `Mathlib-Basic` | `170–240 MB` | `780–910 MB` | `1,850–1,960 MB` |
| 26 | `Core.Budget` *(needs `Ring`/`Zify`/`Linarith`)* | `Mathlib-Basic+Tac` | `180–260 MB` | **`860–1,010 MB`** | `1,920–2,040 MB` |
| 27 | `Core.SortedWitness` | `Mathlib-Basic` | `190–270 MB` | `820–960 MB` | `1,900–2,020 MB` |
| 28 | `Core.OPathFree` | `Mathlib-Basic` | `190–280 MB` | `820–970 MB` | `1,900–2,030 MB` |
| 29 | `Core.Swap01` | `Mathlib-Basic` | `160–220 MB` | `770–890 MB` | `1,850–1,940 MB` |
| 30 | `BoundsD6` | `Mathlib-Basic` | `170–240 MB` | `790–930 MB` | `1,900–2,030 MB` *(cf. `BoundsD5` 2,024M)* |
| 31 | `E2Helpers_D6` | `Mathlib-Basic` | `180–260 MB` | `810–950 MB` | `1,890–2,010 MB` |
| 32 | `E2Bounds_D6` | `Mathlib-Basic` | `190–270 MB` | `830–970 MB` | `1,910–2,040 MB` |
| 33 | `ProfileSortD6_Stage1` | `Mathlib-Basic` | `190–270 MB` | `830–970 MB` | `1,910–2,030 MB` |
| 34 | `ProfileSortD6_Stage3` | `Mathlib-Basic` | `190–270 MB` | `830–970 MB` | `1,910–2,040 MB` |
| 35 | `BridgeD6_Clauses` | `Mathlib-Basic` | `170–240 MB` | `800–920 MB` | `1,880–1,980 MB` |
| 36 | `BridgeD6_Main` | `Mathlib-Basic` | `160–220 MB` | `780–900 MB` | `1,860–1,960 MB` |
| 37 | `LeavesD6_Cov` | `Mathlib-Basic` | `160–220 MB` | `780–900 MB` | `1,860–1,960 MB` |
| 38 | `HairyK5_D6_Core` | `Mathlib-Basic` | `150–210 MB` | `770–890 MB` | `1,850–1,940 MB` |
| 39 | `SoundnessC6_D6_Core` | `Mathlib-Basic` | `140–190 MB` | `760–870 MB` | `1,840–1,930 MB` |
| 40 | `SoundnessC6_D6_Mathlib` | `Mathlib-Full` | `150–210 MB` | **`830–980 MB`** | `1,880–1,960 MB` |

### 2.5 Simplest Design That Meets the Coordinator's Policy

There are two possible readings of the coordinator's `≤ 1,000 MB` / `≤ 2,000 MB` rule:

- **RECOMMENDED — Design S1 (Policy on `RssAnon + RssShmem`, matching `leancap_candidate_v3.py`, `LD7`/`LD8`/`LD10`/`LD3`/`CCKP43`, and actual OOM risk):**
  1. **Keep the Pure-`Init` Data/Cuts/Emit layer (`23` zero-Mathlib modules, `VmRSS ≤ 540 MB`, `RssAnon ≤ 210 MB`):**
     - `CNFCore_D6` (`~300` LOC: exact pure-`Init` computable defs + `leafIdD6` + `ValidCNF` proofs ONLY — no 600-LOC pure-`Init` iff proof rewrite!)
     - `CutsD6_<shard>` (`10` shards, `≤ 60` leaves / `≤ 450` cuts each)
     - `LeavesD6_Data` (`~220` LOC: `leavesD6List`, `ValidLeafMode`, `cnfD6List_valid`, per-shard `rfl` coverage, distinct `leafIdD6`)
     - `EmitCore_D6` (`~70` LOC) + `EmitC6_D6_<shard>` (`10` plain non-`module` 15-line emitters — `#eval` works out-of-the-box, cutting `EmitC6` from `1,904 MB → ≤ 540 MB` total `VmRSS`!)
  2. **Directly reuse frozen audited PR #152 upstream (`v2_B4/` + `d5_lemmas/{BoundsD5, OPathFreeD5, Swap01D5, ProfileSortD5}`) via `8` small (`≤ 350` LOC) new Mathlib modules:**
     - `CNFBridge_D6` (`~50` LOC: proves `D6SAT.cnfGen = Erdos149.cnfGen`, `D6SAT.evalCNF = Erdos149.evalCNF` by `rfl`/induction, linking pure-`Init` `CNFCore_D6` directly to frozen audited `v2_B4/l149/Soundness.lean`!)
     - `BoundsD6` (`~200` LOC), `E2Helpers_D6` (`~320` LOC), `E2Bounds_D6` (`~350` LOC, incl. `profiles6` + `c6free_d6_reduce_and_sort_unordered` reusing `ProfileSortD5.ProfileSortedWitness`, `sort_stage1_inv`, `sort_stage3_inv`!), `BridgeD6` (`~320` LOC), `LeavesD6_Cov` (`~160` LOC), `HairyK5_D6` (`~150` LOC), `SoundnessC6_D6` (`~130` LOC).
  - **Why Design S1 is strictly superior:** Eliminates **`~3,850` LOC** (`Core/` `-1,980`, `ProfileSortD6_*` `-740`, `CNFSemantics_D6` iff proofs `-600`, `--setup` JSON plumbing), eliminates re-audit risk on 5 already-audited PR #152 core files, keeps **100% of modules at `RssAnon+Shmem ≤ 280 MB` (`≤ 350 MB` worst case, `3×` under `1,000 MB`)**, keeps all 23 CNF/Cuts/Emit modules at **`VmRSS ≤ 540 MB`**, and runs through `run_low_lean_candidate_v3.sh 600` identically to verified PR #210 (`LD8`) and PR #214 (`LD7`)!
  - *(Warning if total `VmRSS` were instead enforced literally:)* In Legacy mode, small new Mathlib modules sit at `~1,850–2,040 MB` total `VmRSS` (and cold audit rebuilds of `OPathFreeD5`/`ProfileSortD5` hit `2,176–2,190 MB`, breaching `2,000 MB`!). Therefore, **ONLY if the coordinator explicitly rules that the `1,000 MB` cap applies to total `VmRSS` (incl. reclaimable `RssFile`)** should the builder pay the `+3,850` LOC cost of `PLAN_D6.md`'s `module` + `@[expose] public section` + `--setup` JSON architecture — and in that case Gate 0A must test a **realistic ~300-LOC proof module importing `SimpleGraph.DegreeSum + Zify + Linarith`** (not a 5-line stub!) to confirm `VmRSS ≤ 1,000 MB`, keeping `Core.Budget` split `≤ 250` LOC (`-M 1400`) and keeping `EmitC6_D6_*` plain non-`module` pure-`Init` (`≤ 540 MB` `VmRSS`).

---

## (3) `cake_lpr` Credibility, Full 392-Leaf PySAT Stress Scan, Disk Hygiene, and Memory-Gate Audit

### 3.1 Exact PR #152 `cake_lpr` RSS Calibration vs. `PLAN_D6.md` Projections

Instead of relying on `PLAN_D6.md` §4.1's 4-leaf calibration table (which also contains two profile misattributions noted below), we analyzed **all 180 measured leaves** of PR #152 ([`d5_batch/manifests/lean_cert_manifest.json`](file:///workspace/research/STRC6/d5_batch/manifests/lean_cert_manifest.json)) and ran an independent **full 392/392-leaf PySAT scan** (`/tmp/d6crit2/scan_all_392_pysat.py`, `nice -n 19`, `timeout 300`, `ulimit -v 1500000`, NO LRAT, NO `cake_lpr`):

1. **Exact 180-leaf PR #152 `cake_lpr` RSS law (`R² = 0.9982`, max absolute error `11.9 MB` across all 180 leaves):**
   $$\text{cake\_rss\_mb} = 11.41 + 1.97 \times \frac{\text{nclauses}}{1000} + 57.66 \times \text{lrat\_MiB}$$
2. **PySAT conflicts $\to$ raw LRAT MiB calibration across the top 12 PR #152 leaves:**
   - Across the 11 hardest conflict leaves (`7,988–82,087` conflicts), `MiB_LRAT / 10k PySAT conflicts` lies tightly in **`1.00 – 1.93`** (median **`1.51`**; `n16_r9_p0_4_3_t2a` = `1.89`, `n14_r8_p2_2_2_t2a` = `1.93`, `n15_r8_p0_4_2_t2a` = `1.26`).
   - Only the high-clause tiny-conflict tail leaf `n20_r8_p2_2_2_t2a` (`34,504` clauses, `1,313` conflicts) had a higher per-conflict ratio (`5.75`), due to unit-propagation proof steps over 34.5k clauses, yet its absolute LRAT was only `0.75 MiB` (`cake_rss = 134.95 MB`).
   - *(Misattribution caught in `PLAN_D6.md` §4.1 `L311-312`:)* `PLAN_D6.md` copied per-cell peaks from `BATCH_REPORT.md` §4 onto the wrong profiles — `295.9 MB` was `n14_r8_p2_2_2_t2a` (`4.73 MiB` LRAT, `24,477` conf), whereas `n14_r8_p0_4_2_t2a` (`18,457` conf) was `1.84 MiB` LRAT / **`142.95 MB`**; likewise `135.0 MB` was `n20_r8_p2_2_2_t2a` (`34,504` cl), whereas `n20_r8_p0_3_3_t2a` (`25,240` cl) was **`108.04 MB`**. Fixing these makes the calibration strictly tighter (`R² = 0.9982`).
3. **Full 392/392-Leaf Stage 3b+ PySAT Stress Scan (`/tmp/d6crit2/scan_all_392_pysat.py`):**
   - **ALL `392 / 392` Stage 3b+ leaves solved `UNSAT` (`0` SAT hits)** in **`21.33 s` total wall time** (`49.3 MB` peak PySAT RSS; `764,275` total conflicts; `21,966` total raw CEGAR cuts).
   - **ZERO hidden monster leaves among the `~347` leaves unprobed by `PLAN_D6.md`!** The global maximum conflict count across ALL 392 leaves is indeed **`16,585` conflicts** at **`(15, 8)(0, 5, 1)`** (`11,246` base clauses, `550` raw cuts), followed by `(16, 8)(0, 5, 1)` (`15,840`), `(19, 8)(0, 5, 1)` (`15,681`, `20,222` cl, `0` cuts), `(18, 8)(0, 5, 1)` (`14,575`), and `(14, 8)(0, 5, 1)` (`14,375`).
   - **Credibility of `cake_lpr` RSS & LRAT estimates (`CREDIBLE`):**
     - Applying the `R² = 0.9982` law with a conservative `1.6–2.5 MiB / 10k conf` range (above PR #152's `1.93` max on hard leaves):
       - Hardest conflict leaf `(15, 8)(0, 5, 1)` (`16,585` conf): est. `2.65–4.15 MiB` raw LRAT $\implies$ **`187–273 MB` `cake_lpr` RSS** (even with a `2×` standalone-CaDiCaL variance buffer: `~330–460 MB`, well under the `800 MB` cap!).
       - Hardest `0`-cut mid leaf `(19, 8)(0, 5, 1)` (`15,681` conf, `20,222` cl): est. `2.51–3.92 MiB` LRAT $\implies$ **`196–277 MB` `cake_lpr` RSS**.
       - Largest-clause tail leaf `(30, 8)(4, 1, 1)` (`52,081` cl, `79` conf, `useT2m = false`): `11.41 + 1.97 × 52.08 + 57.66 × (0.8–2.0) ≈ 160–230 MB` `cake_lpr` RSS.
       - Hardest tail leaf (`n ≥ 25`) `(25, 8)(0, 5, 1)` (`28,146` cl, `6,993` conf, `0` cuts): est. `1.1–1.8 MiB` LRAT $\implies$ **`130–170 MB` `cake_lpr` RSS**.
     - **Total LRAT & `.lrat.xz` across all 392 leaves:** `764,275` total conflicts $\implies$ **`~130–230 MiB` total uncompressed LRAT** (`~53–95 MiB` `.lrat.xz` at PR #152's measured `40.8%` `xz -1` ratio `32.175 / 78.885`), squarely within `PLAN_D6.md`'s `~52–166 MB` `.lrat.xz` projection.
     - **Total CNF disk on `/tmp/D6SAT/cnf_lean/`:** `6,184,341` base clauses × PR #152's `20.26` bytes/clause $\times 1.05 \approx$ **`~126 MiB`** (matching `PLAN_D6.md:326`'s `85–140 MB`).
     - *Caveat:* Because `cadical` v2.1.3 (standalone binary in Phase 2) can differ modestly in search trajectory from PySAT `cadical195`, Gate 0B's live LRAT + `cake_lpr_safe` pilot on `(15, 8)(0,5,1)`, `(19, 8)(0,5,1)`, `(14, 7)(0,5,0)`, and `(30, 8)(4,1,1)` remains essential before launching the 392-leaf batch.

### 3.2 Major Hidden Surprise Caught by Full 392-Leaf Scan: `CutsD6_*` Cut Volume (`21,966` Raw Cuts!)

Our full 392-leaf scan uncovered a major scaling oversight in `PLAN_D6.md` §5.2 (`L367, L383, L457`), which rated cut-shard bloat as "Low (`10%`)" and budgeted `≤ 450` core cuts across 10 fixed shards:

| Planned `PLAN_D6` Shard | Leaves | Measured Raw Cuts | Est. Core Cuts (`~47%`) | Max Single-Leaf Raw Cuts | Exceeds `450`-Cut Cap? |
|---|---:|---:|---:|---:|---|
| `CutsD6_r6` | 16 | **`4,616`** | **`~2,169`** | `950` `(15,6)` | **YES (`4.8×`!)** |
| `CutsD6_r7u` | 10 | **`1,450`** | **`~681`** | `850` `(11,7)` | **YES (`1.5×`)** |
| `CutsD6_r7a` (`n=12..16`) | 60 | **`7,600`** | **`~3,572`** | `1,090` `(14,7)(0,5,0)` | **YES (`7.9×`!!)** |
| `CutsD6_r7b` (`n=17..21`) | 60 | **`2,700`** | **`~1,269`** | `850` `(17,7)(0,5,0)` | **YES (`2.8×`)** |
| `CutsD6_r8a` (`n=8..14`) | 63 | **`1,350`** | **`~634`** | `500` `(14,8)(0,5,1)` | **YES (`1.4×`)** |
| `CutsD6_r8b` (`n=15..19`) | 45 | **`4,250`** | **`~1,997`** | `950` `(17,8)(0,5,1)` | **YES (`4.4×`!)** |
| `CutsD6_r8c/d`, `r9`, `r10_12` | 138 | `0` | `0` | `0` | No (`0` cuts) |
| **Total** | **392** | **`21,966`** | **`~10,322`** | `1,090` | **6 / 10 shards breach!** |

Putting `~3,570` literal `C6Tuple` entries into one `CutsD6_r7a.lean` file (`~3.1×` larger than PR #152's `CutsD5_r6` `4.5 MiB` `.olean`!) risks a `~10+ MiB` `.olean` and `+250–400 MB` `RssAnon` elaboration spike. Phase 1C MUST dynamically auto-shard by `drat-trim` core-cut count (`≤ 400` core cuts per shard, yielding `~24–30` tiny pure-`Init` shards, keeping every `CutsD6_*` `.olean ≤ 1.5 MiB` and `RssAnon ≤ 160 MB`).

### 3.3 Disk Safety, W=29 Reserve, and Memory-Gate Compliance

Checked live box state (`df -h`, `/proc/meminfo`, `memacct.py`, `run_low_d5.sh`, `cake_lpr_safe`):
- **Disk & W=29 reserve:** `/workspace` has **`20 GiB` free** (`99G / 125G` used; W=29 guard-paused below `20.0 GiB`, resumes `≥ 21.0 GiB`); `/tmp` has **`117 GiB` free** (`11G / 128G` used). Keeping 100% of `.cnf` (`~126 MiB`), transient `.lrat` (`≤ 15 MiB` peak, 1 leaf at a time, immediate `xz -1` + `rm`), `.lrat.xz` (`~55–100 MiB`), and `.olean` (`~35–45 MiB`) strictly under `/tmp/D6SAT/` uses **`~250–350 MiB` (`< 0.3%` of `/tmp`)**, while `STRC6/d6sat/` `.lean` sources + scripts + SHA-256 manifests use **`< 5 MB`** on `/workspace` — W=29's reserve is untouched.
- **HOWEVER, two operational bugs exist in `PLAN_D6.md`'s reuse of `STRC6/run_low_d5.sh`:**
  1. **Mutates frozen `d5_batch/`:** [`STRC6/run_low_d5.sh:10`](file:///workspace/research/STRC6/run_low_d5.sh#L10) hardcodes `LOG=/workspace/research/STRC6/d5_batch/run_low_d5.log`! Running `~1,600+` $\Delta = 6$ Phase 0–4 jobs through `run_low_d5.sh` writes `~0.5–1 MB` into frozen PR #152's `d5_batch/` directory (breaking `d5_batch_artifacts.sha256` on `run_low_d5.log`).
  2. **No `flock` serialization & no `rc = 75` yield:** Unlike `run_low_lean_candidate_v3.sh`, `run_low_d5.sh` holds no `flock` (relying solely on single-process caller discipline; `cake_lpr_safe:8` locks only `cake_lpr`), and [`run_low_d5.sh:16`](file:///workspace/research/STRC6/run_low_d5.sh#L16) loops `while busy; do sleep 30; done` indefinitely (never exiting `rc = 75`, contradicting `PLAN_D6.md:456`). Currently (`MemAvailable = 10,880 MB`, `reserved_v1 = 4,004 MB`, `effective_free = 6,876 MB`), `memacct.py 2700` admits immediately; if `virtio_balloon` re-inflates to `10 GiB` (`MemAvailable ≈ 2.7 GB`), `run_low_d5.sh 1200` will silently sleep until deflation.
  - *Fix:* Create a tiny versioned `STRC6/d6sat/run_low_d6.sh` (using untouched `sched/memacct.py` unchanged, logging strictly to `/tmp/D6SAT/run_low_d6.log`, acquiring `flock /tmp/strc6_lean.lock` so Lean and SAT/`cake_lpr` share one box-wide serialization lock, and honoring `MAXWAIT` exit `75`).

---

## (4) Summary of Findings (BLOCKING / MAJOR / MINOR) and Concrete Fixes

### BLOCKING

1. **[B1] Reusing `STRC6/run_low_d5.sh` mutates frozen `d5_batch/run_low_d5.log` and lacks shared `flock` serialization / `MAXWAIT` yield.**
   - *Evidence:* [`run_low_d5.sh:10,16`](file:///workspace/research/STRC6/run_low_d5.sh#L10-L16) hardcodes `LOG=/workspace/research/STRC6/d5_batch/run_low_d5.log`, lacks `flock`, and blocks forever on `sleep 30` (contradicting `PLAN_D6.md:456`).
   - *Fix:* Before Phase 0, add a small versioned `STRC6/d6sat/run_low_d6.sh` keeping the identical untouched `sched/memacct.py` gate + `oom_score_adj=1000` + `nice 19` + `prlimit --as=4G`, but logging to `/tmp/D6SAT/run_low_d6.log` (zero writes to `d5_batch/` or `/workspace`), acquiring `flock /tmp/strc6_lean.lock` (shared with `run_low_lean_candidate_v3.sh` for guaranteed 1-heavy-job-at-a-time serialization), and supporting `MAXWAIT` exit `75`.

2. **[B2] Lean memory-policy metric ambiguity + over-engineered `40`-module `Core/` rewrite + 3 unaddressed `module`/`--setup` pitfalls (and missing Fallback F3 bridge).**
   - *Evidence:* Primary records (`d5_harness.py:135`, `LEAN_LOWMEM.md §1`, `493` live `rc=0` builds in `run_low_lean.log` with `median = 184 MB`, `p95 = 263 MB`, `max = 516 MB`) prove PR #152's `~1.95 GB` was total `VmRSS` (~80–85% clean reclaimable `RssFile`), whereas `leancap_candidate_v3.py` and OOM risk measure `RssAnon+Shmem`. Meanwhile `PLAN_D6.md`'s `module`+`--setup` path omits `@[expose] public section` (`DeclModifiers.lean:85-109`), omits `meta import` / non-`module` handling for `#eval` in `EmitC6_D6_*` (`Environment.lean:2150-2197,2522-2539`), uses an unrealistic 5-line stub in Gate 0A (missing `+60–120 MB` elaboration `RssAnon` that puts `Core.Budget` at `860–1,010 MB` `VmRSS`), and its Fallback F3 omits the `D6SAT.cnfGen = Erdos149.cnfGen` bridge needed to call frozen `Soundness.sorted_witness_sat_cnfGen_base`.
   - *Fix:* Lock the coordinator's `≤ 1,000 MB` Lean policy to **`RssAnon + RssShmem`** (matching `leancap_candidate_v3.py`, `LD7`, `LD8`, `LD10`, `LD3`, `CCKP43`) and adopt **Design S1** (§2.5): pure-`Init` `CNFCore_D6` + dynamically sharded `CutsD6_*` + `LeavesD6_Data` + `EmitCore_D6` + plain non-`module` `EmitC6_D6_*` (`VmRSS ≤ 540 MB, RssAnon ≤ 210 MB`) PLUS `8` small (`≤ 350` LOC) Mathlib modules (`CNFBridge_D6`, `BoundsD6`, `E2Helpers_D6`, `E2Bounds_D6`, `BridgeD6`, `LeavesD6_Cov`, `HairyK5_D6`, `SoundnessC6_D6`) directly reusing frozen audited `v2_B4/` + `d5_lemmas/{BoundsD5,OPathFreeD5,Swap01D5,ProfileSortD5}` (`RssAnon ≤ 280 MB`, saving `~3,850` LOC and zero re-audit risk). *(Only if the coordinator explicitly requires total `VmRSS ≤ 1,000 MB` incl. reclaimable `RssFile` should `module`+`--setup` be kept — after adding `@[expose] public section`, keeping `EmitC6_D6_*` plain non-`module` pure-`Init`, and upgrading Gate 0A to a ~300-LOC `DegreeSum + Zify + Linarith` proof module.)*

### MAJOR

3. **[M1] Circular module dependency in `PLAN_D6.md` §5.2 (`E2Bounds_D6` #32 vs. `ProfileSortD6_Stage3` #34).**
   - *Evidence:* `PLAN_D6.md:254,278` state `(e2)`/`(e2-r9)` on `ProfileSortedWitness 6 21` (#34), while `L398` places `c6free_d6_reduce_and_sort_unordered` (consuming `E2Bounds_D6` #32) inside #34.
   - *Fix:* In Design S1, import `ProfileSortD5` (which already defines generic `ProfileSortedWitness`, `sort_stage1_inv`, `sort_stage3_inv`) before `E2Helpers_D6`/`E2Bounds_D6`; or if rewriting `ProfileSort`, state `E2Bounds_D6` on plain `ReducedWitness` (using `S11_set/S10_set/S01_set` + `(S01_set w).card ≤ (S10_set w).card`).

4. **[M2] `CutsD6_*` cut volume underestimated by `~3–8×` across 6 of 10 planned shards (`21,966` raw cuts / `~10,300` est. core cuts).**
   - *Evidence:* Full 392-leaf PySAT scan (`/tmp/d6crit2/scan_all_392_pysat.py`): `r7_12_16` has `7,600` raw cuts (`~3,572` est. core = `7.9×` over the `450`-cut cap!), `r6` has `4,616` (`~2,169` core), `r8_15_19` has `4,250` (`~1,997` core), `r7_17_21` has `2,700` (`~1,269` core), `r7_unsplit` has `1,450` (`~681` core), and `r8_8_14` has `1,350` (`~634` core).
   - *Fix:* Make Phase 1C auto-shard `CutsD6_*` dynamically at **`≤ 400` core cuts per shard** (expecting `~24–30` tiny pure-`Init` cut shards and matching emitters, keeping every `CutsD6_*` `.olean ≤ 1.5 MiB` and `RssAnon ≤ 160 MB`).

5. **[M3] Missing `S11` non-vacuity SAT controls (`k11 ∈ {1, 2, 3}`) and Gate 0B pilot alignment.**
   - *Evidence:* `PLAN_D6.md` §6 tested only `k11 = 0` (`P1_CTRL`) and `unsplit` (`E13_CTRL_unspl`), leaving `S11` Blocks 1–4 untested on any SAT witness; Gate 0B (`L467`) runs `P9` with `useT2m = true` (mismatching Stage 3b+'s `false` at `n = 30`) and omits `(14, 7)(0, 5, 0)` (global #1 raw-cut leaf, `1,090` raw cuts).
   - *Fix:* Add `k11 = 1, 2, 3` SAT controls (`(12,8)(1,4,1) T=15`, `(12,8)(2,2,2) T=15`, `(12,7)(3,1,1) T=15` — all verified `SAT_VERIFIED` in `/tmp/d6crit2/check_item1_encodings.py`) to Phase 0 / Phase 3; run `P9` with `useT2m = false`; add `(14, 7)(0, 5, 0)` to Gate 0B alongside `(15, 8)(0, 5, 1)` and `(30, 8)(4, 1, 1)`.

### MINOR

6. **[m1] `leafIdD6` dependency inversion (`PLAN_D6.md:384-385`):** `LeavesD6_Data` (#13) proves distinctness of `leafIdD6`, which is defined downstream in `EmitCore_D6` (#14). *Fix:* Define `leafIdD6` in `CNFCore_D6`.
7. **[m2] Underspecified `s11BridgeClausesD6` placement & `lightBaseCNF_sound` `hC6` signature (`L73, L244, L400` vs. `/tmp/d6plan/pilot_10leaves.py:108`):** `S11` requires `C6Free sw.G'` (unlike PR #152 `lightBaseCNF_sound`) and `pilot_10leaves.py` appends `S11` after `T2m` while `L73` lists it before `T1/T2b/T2m`. *Fix:* Append `s11BridgeClausesD6` in `cnfD6Gen` immediately after `lightBaseCNF` (before `c6CutClauses`) identically in Lean and `d6_serializer.py`.
8. **[m3] Misattributed PR #152 calibration rows in §4.1 (`L311-312`):** `295.9 MB` was `(14,8)(2,2,2)`, not `(14,8)(0,4,2)` (`143.0 MB`); `135.0 MB` was `(20,8)(2,2,2)`, not `(20,8)(0,3,3)` (`108.0 MB`). *Fix:* Replace §4.1 table with the exact `lean_cert_manifest.json` rows and the 180-leaf `R² = 0.9982` regression (`11.41 + 1.97·(cl/1k) + 57.66·lrat_MiB`).
9. **[m4] Spec & implementation slips (`L126, L150, L225 vs L296, L80/402, L86`):**
   - Pin `r12Light` `useT2m := false` consistently across `L225` and `L296`.
   - Correct `L150`: `(7, 7)` has $\binom{7}{2} = 21$ (edge-feasible via $K_7$, refuted by `T1` $C_6$ cuts), whereas `(7, 6)` has $19 < 21$.
   - Correct `L126` Stage 1 row: pure `(e1)` gives `r0 = 12: maxN = 22` (`114` cells); `maxN = 20` (`112` cells) additionally uses `E(G'[O]) = ∅`.
   - In `HairyK5_D6`, prove degree-`≥ 2 ⇒ core` analytically (`fin_cases a`), NOT via `Fin 15` triple `decide` ($3,375$ tuples).
   - In Phase 4 Audit, verify every `EmitC6_D6_<shard>` invokes `emitShardD6 leavesD6_<shard>` on the exact shard symbol concatenated in `LeavesD6_Data.leavesD6List`, and that the emitted directory contains the exact `392` distinct `leafIdD6` filenames matching `leavesD6List` 1-to-1.
10. **[m5] Stale figures (`L363, L456`):** Pinned Mathlib has `8,241 / 8,311` (`99.16%`) `module` `.lean` files (`100%` of our `1,398`-module closure), not `3,996 / 4,009`; `run_low_d5.sh` never exits `rc = 75` (addressed by B1).

---

Verdict: READY-AFTER-FIXES
