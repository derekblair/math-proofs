# Execution Plan v2 (`STRC6/d6sat/PLAN_D6_v2.md`): Closing $\Delta = 6$ for $k = 3$ ($\omega'_2(G) \le 20$ for $C_6$-Free Graphs with $\Delta(G) \le 6$)

- **Date:** 2026-11-30 (PST)
- **Supersedes:** [`STRC6/d6sat/PLAN_D6.md`](file:///workspace/research/STRC6/d6sat/PLAN_D6.md) (incorporates **100%** of [`STRC6/d6sat/CRITIQUE_D6.md`](file:///workspace/research/STRC6/d6sat/CRITIQUE_D6.md) findings `B1, B2, M1–M3, m1–m5` and [`STRC6/d6sat/RUNNER_REVIEW.md`](file:///workspace/research/STRC6/d6sat/RUNNER_REVIEW.md) runner hardening).
- **Target Theorem:** Every finite simple $C_6$-free graph $G$ with $\Delta(G) \le 6$ satisfies $\omega'_2(G) \le 5(\Delta - 2) = 20$ (refuting $T = 21$), sharp via the 15-vertex hairy $K_5$ graph $H_{3,6}$ ($|V| = 15$, $|E| = |C| = 20$, $2$ pendant leaves per $K_5$ core vertex).
- **Context in $k = 3$ ($\Delta \ge 4$):** $\Delta \ge 7$ purely Lean-verified (`ld7/` PR #214, `ld8/` PR #210, `ld10/`, `ld3/`, `cckp43/`); $\Delta = 5$ SAT + Lean certified (`max = 15`, PR #152); $\Delta = 4$ disproved (`11 > 10`, PR #185). **$\Delta = 6$ is the final remaining case of $k = 3$ ($\Delta \ge 4$).**
- **Selected Architecture (Summary):** **Stage 3b+ Enhanced `ReducedWitness` SAT + Lean pipeline (`73` cells / `392` leaves)** — independently verified `392/392` UNSAT (`0` SAT hits, `0` empty clauses, `0` bad literals, global peak `16,585` conflicts at `(15, 8)(0, 5, 1)`) in `21.33 s` total PySAT time — with `(e1) + (e2) + (e2-r9)`, `not2a`, selective `T2m` (`k11 == 0 ∧ n ≤ 24`), clean disjoint `S11` binary clauses, dynamic `CutsD6_*` auto-sharding (`≤ 400` core cuts & `≤ 60` leaves/shard), and **Lean `v4.33.1` `module` + `--setup` (omitting `.olean.private`/`.olean.server`) as the PRIMARY design for every Mathlib-importing module** — satisfying the user's locked **`TOTAL VmRSS ≤ 1 GB`** policy (`≤ 540 MB` pure-`Init` layer, `755–955 MB` across all `18` `module`-native Mathlib modules, with Pitfalls A–C fixed), while retaining Legacy Design S1 strictly as documented **Fallback F3** (which would require the `≤ 2000 MB` planner+builder both-agree exception and user escalation if any module exceeds `2 GB`).
- **Hard Operational Constraints Respected:**
  - `W = 29` stays untouched and paused; `sched/memacct.py`, `sched/memacct_v2.py`, `d5_batch/`, `d5_lemmas/`, `v2_B4/`, `ld*`, `cckp43/`, and `LTS189` are **never modified**.
  - `/workspace` disk reserve (`~20 GiB` free) is **never** used for `.cnf`, `.drat`, `.core`, `.lrat`, `.lrat.xz`, `.olean`, or runner logs — only `.lean` sources, small Python drivers, `run_low_d6.sh`, and SHA-256 JSON/text manifests (`< 5 MB`, hard abort at `≥ 25 MB` or `/workspace < 18.0 GiB`) live under `STRC6/d6sat/`.
  - All CNFs, transient `.lrat`, compressed `.lrat.xz`, `.olean` outputs, and runner logs live strictly under `/tmp/D6SAT/` (`117 GiB` free; peak `~250–350 MiB`, `< 0.3%` of `/tmp`).
  - Every heavy job runs strictly sequentially (1 heavy job at a time), sharing `/tmp/strc6_lean.lock` across patched `STRC6/d6sat/run_low_d6.sh` (SAT/`drat-trim`/`cake_lpr_safe`) and `STRC6/run_low_lean_candidate_v3.sh` (Lean).

### Changelog vs. `PLAN_D6.md` (`CRITIQUE_D6` + `RUNNER_REVIEW` + User Metric Decision)

| Finding | Resolution Applied in `PLAN_D6_v2.md` |
|---|---|
| **[B1]** `run_low_d5.sh` mutates `d5_batch/run_low_d5.log`, lacks `flock`/`MAXWAIT` | Replaced everywhere with patched `STRC6/d6sat/run_low_d6.sh` (Gate 0R applies `RUNNER_REVIEW.md` `B1, M1–M4, m1–m4` to `run_low_d6_candidate.sh` before Phase 0: `/tmp/D6SAT/run_low_d6.log`, shared `/tmp/strc6_lean.lock` unlocked during sleep + `8>&-` + pgrp traps, integer-validated `MAXWAIT` $\to$ `rc=75`). |
| **[B2]** Lean memory-metric decision (`TOTAL VmRSS ≤ 1 GB`), Pitfalls A–C, missing F3 bridge | User locked the **`≤ 1 GB` cap to TOTAL `VmRSS` (incl. file-backed Mathlib mappings)**. §5 therefore makes **`module` + `--setup`** the **PRIMARY** design for all `18` Mathlib-importing modules (`VmRSS 755–955 MB`, `RssAnon 140–265 MB`) with Pitfalls A–C fixed (`@[expose] public section`, plain non-`module` pure-`Init` `EmitCore_D6`/`EmitC6_D6_*`, split `Core.Budget_A`/`B`, mandatory realistic ~300-LOC Gate 0A), and keeps Legacy Design S1 (with explicit `~50`-LOC `CNFBridge_D6`) strictly as documented **Fallback F3** requiring the `≤ 2000 MB` both-agree exception (and user escalation above `2 GB`). |
| **[M1]** Circular import `E2Bounds_D6` (#32) vs `ProfileSortD6_Stage3` (#34) | §5.4 fixes dependency DAG cleanly in BOTH primary `module`+`--setup` (`ProfileSortD6_Stage1`/`Stage3` strictly upstream of `E2Helpers_D6` $\to$ `E2Bounds_D6` $\to$ `ReduceD6`) and Fallback F3 (`ProfileSortD5` strictly upstream of `E2Helpers_D6` $\to$ `E2Bounds_D6`). Zero cycles. |
| **[M2]** Cut-shard bloat (`21,966` raw cuts / `~10,322` est. core across 6/10 fixed shards) | §4.2 & §5.2 replace 10 fixed cut shards with dynamic Phase 1C auto-sharding at **`≤ 400` core cuts AND `≤ 60` leaves per shard** (splitting any individual `> 400`-core-cut leaf into `≤ 400`-cut sub-lists concatenated via `++`), yielding `~32–40` tiny pure-`Init` shards (`≤ 1.4 MiB` `.olean`, `RssAnon ≤ 160 MB`). |
| **[M3]** Missing `S11` SAT controls (`k11 ∈ {1,2,3}`) & Gate 0B pilot gaps | §6 adds 3 verified `S11` SAT controls (`k11 = 1, 2, 3`, exercising Blocks 1–4) alongside `k11 = 0` `T2m` and `unsplit` (`5` SAT controls total), switches `P9` to `useT2m = false`, and adds `(14,7)(0,5,0)` (#1 raw cuts), `(15,8)(0,5,1)` (#1 conflicts), `(30,8)(4,1,1)` (`useT2m=false`, #1 clauses), and `(13,12)` `r12Light` to the ordered 18-job Gate 0B pilot. |
| **[m1]** `leafIdD6` dependency inversion (`LeavesD6_Data` vs `EmitCore_D6`) | §5.2 defines `leafIdD6` inside `CNFCore_D6` (strictly upstream of `LeavesD6_Data` and `EmitCore_D6`). |
| **[m2]** `s11BridgeClausesD6` placement & `hC6` signature mismatch | §3.3 & §5.3 pin exact clause order (`lightBaseCNF ++ s11BridgeClausesD6 ++ c6CutClausesD6`) in both Lean `cnfD6Gen` and Python `d6_serializer.py`; `s11BridgeClausesD6_sound` takes `hC6 : C6Free sw.G'` and composes inside `cnfD6_sat_of_sorted`. |
| **[m3]** Misattributed PR #152 calibration rows in §4.1 | §4.1 replaces table with exact `lean_cert_manifest.json` rows (`(14,8)(2,2,2)` `295.9 MB` vs `(14,8)(0,4,2)` `143.0 MB`; `(20,8)(2,2,2)` `135.0 MB` vs `(20,8)(0,3,3)` `108.0 MB`) and the exact 180-leaf `R² = 0.9982` law (`11.41 + 1.97*(cl/1k) + 57.66*lrat_MiB`). |
| **[m4]** 5 spec/impl slips (`r12Light` `useT2m`, `(7,7)`, Stage 1, `HairyK5`, emit audit) | All 5 fixed: `r12Light` `useT2m := false` everywhere (§3.2, §3.7); `(7,6)` edge-infeasible vs `(7,7)` killed by `T1` (§2.1); Stage 1 pure `(e1)` = `114` cells (`r0=12: maxN=22`), `+ E(G'[O])=∅` = `112` cells (§2.1); `HairyK5_D6` proves `deg ≥ 2 ⇒ core` via `fin_cases a` on 10 pendant vertices, NOT `Fin 15` triple `decide` (§1.2, §5.2); Phase 4 audit checks every `EmitC6_D6_*` shard symbol + exact 392-file 1-to-1 match (§1.2, §4.2). |
| **[m5]** Stale Mathlib `module` counts (`3,996/4,009`) & `run_low_d5.sh` `rc=75` claim | Updated to verified `8,241 / 8,311` (`99.16%`) pinned Mathlib `.lean` files (`0 / 1,398` non-`module` in closure, `0` public `import all` edges) (§5.1) and `run_low_d6.sh` `MAXWAIT` `rc=75` (§4.2, §7.1). |

---

## (1) End-to-End Certification Chain and Trusted Computing Base (Exact PR #152 Pattern)

We replicate the audited, tamper-tested certification architecture of PR #152 adapted to $\Delta = 6, T = 21$, dynamically sharded for low Lean RSS and clean `/tmp` storage.

### 1.1 Logical Flow: From Arbitrary Graph to External UNSAT Certificates

```text
  Arbitrary finite simple C6-free G on Fin N, G.maxDegree <= 6, strong clique C (|C| >= 21)
        │
        │  [PROVED IN LEAN: strong_clique_reduction6_c6 + lemma4_bounds_6_21]
        ▼
  ReducedWitnessC6 6 21  (n', r0) ∈ casesD6 (151 general cells), C6Free G'
        │
        │  [PROVED IN LEAN: (a1) orientAnchorDeg (swap01) + SB1/SB2 sort_stage1_inv / sort_stage3_inv]
        │  [+ (e1) no_P3_in_O_of_c6Free + (e2) r0∈{10,11,12} + (e2-r9) r0=9]
        ▼
  ProfileSortedWitness 6 21  with:
    • (sw.n', sw.r0) ∈ casesD6C6  (73 cells)
    • (sw.k11, sw.k10, sw.k01) ∈ profiles6 sw.r0  (k10 ≥ k01)
    • per-profile (e2)/(e2-r9) caps on r0 ∈ {9, 10, 11, 12}
    • C6Free sw.G'
        │
        │  [PROVED IN LEAN: leavesD6List_covered + cnfD6_sat_of_sorted]
        ▼
  ∃ p ∈ leavesD6List (392 leaves), ∃ σ : ℕ → Bool, evalCNF σ (cnfD6 p) = true
    (exact clause order: cnfGen/profileUnits/minDeg/[b1Zero] ++ s11BridgeClausesD6
     ++ c6CutClausesD6 (upfront T1/T2b/sel-T2m ++ pruned residual extraCuts))
        │
        │  [PROVED IN LEAN: cnfD6List_valid (1 ≤ |l| ≤ cnfD6NumVars p)]
        │  [EXECUTED BY LEAN #eval: plain pure-Init EmitC6_D6_s<k>.lean → /tmp/D6SAT/cnf_lean/<leaf>.cnf]
        │  [CROSS-CHECKED: 392/392 SHA-256 byte-identical vs Python d6_serializer.py + DIMACS audit]
        ▼
  392 authoritative DIMACS .cnf files on /tmp/D6SAT/cnf_lean/
        │
        │  [UNTRUSTED SOLVER via run_low_d6.sh: /workspace/tools/sms/cadical_sms/build/cadical
        │   -q --lrat=true --binary=true (NO -t) → /tmp/D6SAT/lrat/<leaf>.lrat]
        │  [TRUSTED CHECKER via run_low_d6.sh: /workspace/tools/cake_lpr/cake_lpr_safe
        │   <leaf>.cnf <leaf>.lrat → rc == 0 AND stdout.strip().endswith("s VERIFIED UNSAT")]
        │  [ARCHIVE: xz -1 → /tmp/D6SAT/lrat_xz/<leaf>.lrat.xz; rm raw .lrat; SHA-256 manifests]
        ▼
  Discharges external hypothesis hUNSAT : ∀ p ∈ leavesD6List, ∀ σ, evalCNF σ (cnfD6 p) = false
        │
        │  [PROVED IN LEAN: c6free_strong_clique_bound_deg6_conditional / _mathlib]
        ▼
  C.card ≤ 20   (sharpness |C| = 20 proved UNCONDITIONALLY in Lean via HairyK5_D6.lean)
```

### 1.2 Exact Boundary: What IS Proved in Lean vs. What Is Checked Externally

#### A. Proved Unconditionally Inside the Lean `v4.33.1` Kernel (Axioms `⊆ {propext, Classical.choice, Quot.sound}`)
Zero `sorry`, zero `admit`, zero `native_decide`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero custom `axiom`/`opaque`/`unsafe`/`partial`:
1. **Witness Reduction, Orientation, Sorting & Pruning (`c6free_d6_reduce_and_sort_unordered`):**
   - Given `{N : ℕ}`, `G : SimpleGraph (Fin N)`, `MaxDegreeLe G 6`, `IsStrongClique G C 21`, `C6Free G`, constructs `sw : ProfileSortedWitness 6 21` satisfying `(sw.n', sw.r₀) ∈ casesD6C6` (73 cells), `(sw.k11, sw.k10, sw.k01) ∈ profiles6 sw.r₀` ($k_{10} \ge k_{01}$ via `orientAnchorDeg` on plain `ReducedWitness`), exact per-profile `(e2)` and `(e2-r9)` caps on `r0 ∈ {9, 10, 11, 12}`, and `C6Free sw.G'`.
2. **Leaf Coverage & Encoding Soundness (`leavesD6List_covered`, `cnfD6_sat_of_sorted`, `c6free_6_21_implies_cases_sat`):**
   - Proves every such `sw` matches a leaf `p ∈ leavesD6List` (`leavesD6List.length = 392`) and `∃ σ : ℕ → Bool, evalCNF σ (cnfD6 p) = true`.
   - Every clause family is proved sound inside Lean: `cnfGen` (`coreClauses`, `atMostSeq`, `atLeastSeq`, `lexGeEnc` SB2), `profileUnitClausesD6`, min-degree `atLeastSeq` (`dMin = max 1 (r0 - 6)`), `b1ZeroClausesD6` (`r0 = 12`), clean 4-block disjoint `s11BridgeClausesD6` (via `hC6 : C6Free sw.G'`), upfront `T1`/`T2b`/selective-`T2m` $C_6$ cuts, and all `drat-trim`-pruned residual `extraCuts` (filtered through `validC6Tuple p.n`).
   - In the primary `module`+`--setup` design, `Core.SortedWitness` proves `sorted_witness_sat_cnfGen_base` directly against pure-`Init` `CNFCore_D6` + `CNFSemantics_D6`. (If Fallback F3 Legacy Design S1 were ever activated under a `≤ 2000 MB` both-agree exception, `CNFBridge_D6` (`~50` LOC) proves `D6SAT.cnfGen = Erdos149.cnfGen` and `D6SAT.evalCNF = Erdos149.evalCNF` by `rfl`/structural induction to link `CNFCore_D6` directly to frozen `v2_B4/l149/Soundness.lean`.)
3. **DIMACS Literal Validity (`cnfD6List_valid`):**
   - Proves `∀ p ∈ leavesD6List, ValidCNF (cnfD6NumVars p + 1) (cnfD6 p)`, guaranteeing `1 ≤ l.natAbs ≤ cnfD6NumVars p` (zero `0`-literals, zero out-of-range variables) across all 392 leaves.
4. **Conditional Upper Bound (`c6free_strong_clique_bound_deg6_conditional` & `_mathlib`):**
   - Proves `hUNSAT → C.card ≤ 20` on pure Mathlib definitions (`G.maxDegree ≤ 6`, `¬ ∃ u (p : G.Walk u u), p.IsCycle ∧ p.length = 6`, `G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2`, `C.card ≤ 20`).
5. **Unconditional Sharpness Lower Bound (`hairyK5_d6_sharpness` in `HairyK5_D6.lean`):**
   - Proves unconditionally (zero SAT dependency) that the 15-vertex hairy $K_5$ graph $H_{3,6}$ (`Fin 15`, core $K_5 = \{0, 2, 3, 4, 5\}$ + 2 pendant leaves per core vertex, degree sequence `[1×10, 6×5]`) has `maxDegree ≤ 6`, no Mathlib `Walk.IsCycle` of length 6, and a Mathlib strong clique of cardinality `20`.
   - **`[m4]` Low-Memory Proof Requirement:** Prove `degree ≥ 2 ⇒ core` (hence every cycle vertex lies in the 5-vertex core, ruling out $C_6$ by pigeonhole!) **analytically via `fin_cases a` on the 10 pendant vertices** (checking only 10 degree-1 vertices), **NOT** via `∀ a b c : Fin 15, ... := by decide` ($15^3 = 3,375$ tuples > `LEAN_LOWMEM.md`'s 2,000-node cap).

#### B. Discharged Externally (Lean `#eval` $\to$ CaDiCaL $\to$ `cake_lpr_safe`)
1. **Authoritative Lean DIMACS Emission (`EmitC6_D6_s<k>.lean`):**
   - Each dynamically matched plain pure-`Init` emitter calls `cnfD6Gen p 6 21` directly (definitionally identical to `cnfD6 p` and `cnfD6NumVars p`) and streams `p cnf {nv} {cls.length}` + clauses to `/tmp/D6SAT/cnf_lean/<leafIdD6 p>.cnf`.
   - `LeavesD6_Data` proves by `rfl` that `leavesD6List` equals the exact concatenation of all `leavesD6_s<k>` shard lists (`length = 392`) and that all 392 `leafIdD6` filenames (defined upstream in `CNFCore_D6` per `[m1]`) are pairwise distinct.
   - **`[m4]` Phase 4 Emission Audit Requirement:** In addition to 392/392 SHA-256 byte-identity vs Python `d6_serializer.py` and `audit_dimacs_file` (`0` empty clauses, exact header counts, `1 ≤ |l| ≤ nv`), the independent audit script MUST inspect every `EmitC6_D6_s<k>.lean` source to confirm it invokes `emitShardD6 leavesD6_s<k>` on the exact shard symbol concatenated in `LeavesD6_Data.leavesD6List`, AND verify that the set of files in `/tmp/D6SAT/cnf_lean/` matches the exact 392 distinct `leafIdD6` filenames 1-to-1.
2. **Untrusted Proof Generation (`CaDiCaL`):** `/workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true` (strictly **no `-t`**, SIGSTOP-safe), invoked sequentially via patched `STRC6/d6sat/run_low_d6.sh`. Outside the TCB.
3. **Trusted Proof Checking (`cake_lpr_safe`):** HOL4/CakeML-verified `/workspace/tools/cake_lpr/cake_lpr_safe` (`cake_lpr.bin` verified `4/4 OK` against `/workspace/tools/cake_lpr/cake_lpr.sha256`), invoked sequentially via patched `STRC6/d6sat/run_low_d6.sh`. Acceptance strictly requires **`rc == 0` AND `stdout.strip().endswith("s VERIFIED UNSAT")`**. Immediately compressed via `xz -1` to `/tmp/D6SAT/lrat_xz/<leaf_id>.lrat.xz`, raw `.lrat` deleted, SHA-256 logged to `STRC6/d6sat/manifests/`.
4. **Independent Re-Encode & Fresh Audit (Defense-in-Depth, Outside Formal TCB):** Phase 3 runs an independent Totalizer + suffix-SB2 Python encoder (`reenc/encoder_d6.py`) + CaDiCaL + `cake_lpr_safe` on all 392 leaves + 3 `k10 < k01` mirror checks + all 5 SAT non-vacuity controls (`k11 = 0, 1, 2, 3` + `unsplit`). Phase 4 runs a fresh zero-`.olean`-reuse cold rebuild in `/tmp/D6AUDIT`, full 392/392 re-emission byte-identity check, full 392/392 `.lrat.xz` decompression + `cake_lpr_safe` replay, and a 10-case adversarial tamper suite.

### 1.3 Complete Trusted Computing Base (TCB)
1. **Lean `v4.33.1` kernel** + standard axioms `{propext, Classical.choice, Quot.sound}` across all compiled `D6SAT` Lean modules (zero `sorry`/`native_decide`/custom axioms).
2. **Lean `#eval` DIMACS serializer** (`EmitCore_D6.lean` + `EmitC6_D6_s<k>.lean`), backed by `cnfD6List_valid`, shard-symbol verification, and 392/392 byte-identity on cold rebuild with `0` empty clauses.
3. **HOL4/CakeML-verified `cake_lpr` binary** (`cake_lpr.bin` via `cake_lpr_safe`, verified against `cake_lpr.sha256`), certifying all 392/392 binary LRAT proofs as `s VERIFIED UNSAT`.
4. *(Outside TCB):* CaDiCaL, `drat-trim`, Python `d6_serializer.py`, and independent Totalizer re-encode (`reenc_d6`).

---

## (2) Cell/Leaf Decomposition, Completeness Argument, and Hybrid vs. Full `ReducedWitness` Decision

### 2.1 Pruning Progression & Exact 73-Cell / 392-Leaf Decomposition (`Stage 3b+`)

All counts below were independently derived and verified in both `/tmp/d6plan/verify_math.py` and `/tmp/d6crit2/check_item1_math.py`, and all **392/392** Stage 3b+ leaves were independently solved `UNSAT` in `/tmp/d6crit2/scan_all_392_pysat.py` (`21.33 s` total, `0` SAT hits, `0` empty clauses, `0` bad literals across `6,184,341` base clauses):

1. **Unordered Anchor Profiles `profiles6(r0)` ($k_{11} + k_{10} + k_{01} = r_0 - 2$, $k_{11} + k_{10} \le 5$, $k_{11} + k_{01} \le 5$, $k_{10} \ge k_{01}$):**
   - `r0 = 6` (`9`): `(0,2,2), (0,3,1), (0,4,0), (1,2,1), (1,3,0), (2,1,1), (2,2,0), (3,1,0), (4,0,0)`
   - `r0 = 7` (`12`): `(0,3,2), (0,4,1), (0,5,0), (1,2,2), (1,3,1), (1,4,0), (2,2,1), (2,3,0), (3,1,1), (3,2,0), (4,1,0), (5,0,0)`
   - `r0 = 8` (`9`): `(0,3,3), (0,4,2), (0,5,1), (1,3,2), (1,4,1), (2,2,2), (2,3,1), (3,2,1), (4,1,1)`
   - `r0 = 9` (`6`): `(0,4,3), (0,5,2), (1,3,3), (1,4,2), (2,3,2), (3,2,2)`
   - `r0 = 10` (`4`): `(0,4,4), (0,5,3), (1,4,3), (2,3,3)`
   - `r0 = 11` (`2`): `(0,5,4), (1,4,4)`
   - `r0 = 12` (`1`): `(0,5,5)`

2. **Pruning Progression (`151 → 73` cells; `[m4]` Stage 1 row corrected):**

| Stage | Pruning Applied | Cells | Leaves | `n` Range per `r0` (`6, 7, 8, 9, 10, 11, 12`) | Max Vars / Clauses |
|---|---|---:|---:|---|---|
| **Stage 0 (Raw)** | `lemma4_bounds_6_21` only | 151 | 542 | `7..22, 7..26, 8..30, 9..31, 10..32, 11..33, 12..34` | `21,635 / 122,560` |
| **Stage 1a (`+(e1)` pure)** | Generic `no_P3_in_O_of_c6Free` (`r0 ≥ 9`, `deg_S ≥ r0 - 7`) | 114 | 442 | `7..22, 7..26, 8..30, 9..26, 10..23, 11..22, 12..22` | `12,265 / 52,081` |
| **Stage 1b (`+ E(O)=∅` at `r0=12`)** | `(e1)` + Step 1 (`E(G'[O]) = ∅` at `r0 = 12`, `deg_S = 6`) | 112 | 440 | `7..22, 7..26, 8..30, 9..26, 10..23, 11..22, 12..20` | `12,265 / 52,081` |
| **Stage 2 (`+(e2)`)** | `|O| ≤ 2` (`r0=10,11`; `(2,3,3)→0`), `|O| ≤ 1` (`r0=12`) | 85 | 369 | `7..22, 7..26, 8..30, 9..26, 10..12, 11..13, 12..13` | `12,265 / 52,081` |
| **Stage 3 (`+(e2-r9)`)** | Exact per-profile `r0=9` caps `(5,4,3,2,1,0)` | 73 | 282 | `7..22, 7..26, 8..30, 9..14, 10..12, 11..13, 12..13` | `12,265 / 52,081` |
| **Stage 3b (`ROUTES.md`)** | `+ r0=7` split `n = 14..20` *(hidden hotspot `(13,7)`: `58,778` conf)* | 73 | 359 | Same 73 cells | `12,265 / 52,081` |
| **Stage 3b+ (SELECTED)** | **`+ r0=7` split `n = 12..21` + selective `T2m`** | **73** | **392** | **Same 73 cells; ALL 392/392 leaves `≤ 16,585` conflicts!** | **`12,265 / 52,081`** |
| **Stage 4 (Fallback F2)** | `+ n' ≤ 24` via `CCKP43`+TB+Step 5 (`r0=7` split `12..21`) | 65 | 336 | Caps `r0=7,8` at `n ≤ 24` (`-8` cells / `-56` trivial `0`-cut leaves) | `8,263 / 35,447` |

3. **Exact Band-by-Band Breakdown of `leavesD6List` (`73` cells, `392` leaves; full 392-leaf PySAT scan metrics):**

| Band `r0` | `n` Range | Cells | Mode (`LeafModeD6`) | Profiles / Per-Profile `n` Cap | Leaves | Max Clauses | Sum Raw Cuts | Max Conflicts |
|---:|---|---:|---|---|---:|---:|---:|---:|
| `6` | `7..22` | 16 | `unsplit` (`not2a`, `T1`) | All 9 covered jointly | **16** | `17,745` | `4,616` | `12,772` |
| `7` (low/hi) | `7..11, 22..26` | 10 | `unsplit` (`not2a`, `T1`) | All 12 covered jointly | **10** | `32,012` | `1,450` | `13,579` |
| `7` (mid) | `12..21` | 10 | `light` (`not2a`, sel-`T2m`, `S11`) | All 12 of `profiles6 7` | **120** | `20,518` | `10,300` | `13,780` |
| `8` (mid) | `8..24` | 17 | `light` (`not2a`, sel-`T2m`, `S11`) | All 9 of `profiles6 8` | **153** | `35,447` | `5,600` | **`16,585`** |
| `8` (tail) | `25..30` | 6 | `light` (`not2a`, `useT2m=false`, `S11`) | All 9 of `profiles6 8` | **54** | **`52,081`** | `0` | `6,993` |
| `9` | `9..14` | 6 | `light` (`not2a`, sel-`T2m`, `S11`) | `(0,4,3):9..14`, `(0,5,2):9..13`, `(1,4,2):9..12`, `(1,3,3):9..11`, `(2,3,2):9..10`, `(3,2,2):9` | **21** | `10,960` | `0` | `8,374` |
| `10` | `10..12` | 3 | `light` (`not2a`, sel-`T2m`, `S11`) | `(0,4,4), (0,5,3), (1,4,3): 10..12`; `(2,3,3): 10` | **10** | `12,487` | `0` | `151` |
| `11` | `11..13` | 3 | `light` (`not2a`, sel-`T2m`, `S11`) | `(0,5,4), (1,4,4): 11..13` | **6** | `15,870` | `0` | `202` |
| `12` | `12..13` | 2 | `r12Light` (`(0,5,5)`, `b1Zero`, `useT2m=false`) | Unique profile `(0,5,5)`: `12..13` | **2** | `18,106` | `0` | `65` |
| **Total** | — | **73** | — | — | **392** | **`52,081`** | **`21,966`** | **`16,585`** |

*(`[m4]` Corrected edge-feasibility note: `(7, 6)` has $\binom{7}{2} - 2(7 - 6) = 19 < 21$ (edge-infeasible, `0` conflicts), whereas `(7, 7)` has $\binom{7}{2} = 21$ (edge-feasible via $K_7$, immediately refuted by `T1` $C_6$ cuts in `0` conflicts / `0.001 s`); both are retained in `casesD6C6` to keep `mem_casesD6C6_iff` uniform, identical to `(7, 5)` in PR #152.)*

### 2.2 Completeness Argument (Every Counterexample Hits a Leaf in `leavesD6List`)

Given any finite simple $C_6$-free graph $G$ on `Fin N` with $\Delta(G) \le 6$ and a strong clique $C \subseteq E(G)$ of size $|C| \ge 21$:
1. **Hereditary Reduction (`strong_clique_reduction6_c6`, `T = 21 ≥ 1`):** Yields `w₀ : ReducedWitnessC6 6 21` with `C6Free w₀.G'`, $6 \le w_0.r_0 \le 12$, $n' \ge 7$, $w_0.r_0 \le w_0.n'$.
2. **General Budget (`lemma4_bounds_6_21`):** Restricts $(w_0.n', w_0.r_0) \in \text{casesD6}$ (`151` cells: `maxN = 22, 26, 30, 31, 32, 33, 34` for `r0 = 6..12`).
3. **Anchor Orientation & Profile Sorting (`orientAnchorDeg` + `sort_stage1_inv` + `sort_stage3_inv`):** Swaps $0 \leftrightarrow 1$ iff $\deg(0) < \deg(1)$ (preserving $n', r_0, k_{11}$, `C6Free`), sorts $S$ into $S_{11} \sqcup S_{10} \sqcup S_{01}$ (`SB1`, $k_{01} \le k_{10} \implies (k_{11}, k_{10}, k_{01}) \in \text{profiles6 } r_0$), and sorts $O$ into lex-decreasing order (`SB2`), yielding `sw : ProfileSortedWitness 6 21` with `C6Free sw.G'`.
4. **$C_6$-Free Pruning `(e1) + (e2) + (e2-r9)`:** For `r0 ≥ 9`, `(e1)` (`no_P3_in_O_of_c6Free`) gives $\deg_O(o) \le 1$; `(e2)` caps `r0 = 12` to `|O| ≤ 1` (`(0,5,5)` via `reduced_regular_at_two_delta`), `r0 = 11` to `|O| ≤ 2`, `r0 = 10` to `|O| ≤ 2` and `(2,3,3) → |O| = 0`; `(e2-r9)` enforces exact caps `(5, 4, 3, 2, 1, 0)` on the 6 profiles of `r0 = 9`. Thus `(sw.n', sw.r₀) ∈ casesD6C6` (73 cells) plus per-profile caps at `r0 ∈ {9, 10}`.
5. **Leaf Exhaustiveness (`leavesD6List_covered`):** `r0 = 6` (`7..22`) and `r0 = 7` (`7..11 ∪ 22..26`) match `unsplit` (`LeafCompat` unconstrained in profile); `r0 = 7` (`12..21`), `r0 = 8` (`8..30`), `r0 = 9..11` match `light` for every `(n, p)` within the proved `(e2)`/`(e2-r9)` bounds; `r0 = 12` (`12..13`) matches `r12Light`. Per-shard `rfl` key coverage (`≤ 60` keys per shard) completes the cover with zero uncovered tuples. $\square$

### 2.3 Hybrid (`LD7` Analytical Lemmas + Residual SAT) vs. Full `ReducedWitness` Decision

| Metric | **Architecture A: Stage 3b+ `ReducedWitness` (SELECTED)** | Architecture B: Stage 4 (`+ n' ≤ 24` cap, Fallback F2) | Architecture C: Tutte–Berge Hybrid (`FixedW` + `RW n'≤21`) |
|---|---:|---:|---:|
| **Total SAT Leaves** | **`392`** (`73` cells) | `336` (`65` cells; drops `56` trivial `< 0.1 s` leaves) | `~392–422` (`272` `RW n'≤21` + `~120–150` `FixedW`) |
| **Hard Mid-Band Leaves** | Same `r0 = 6..9` (`n ≤ 21`) | Same `r0 = 6..9` (`n ≤ 21`) | STILL keeps ALL 272 `RW n'≤21` leaves |
| **Lean SAT Bridges** | **1** (`ReducedWitness` only) | 1 (`ReducedWitness` only) | **2** (`ReducedWitness` + `FixedW` + `lex_ge` on $I_0$) |
| **Coupling to `CCKP43`/`LD3`/`LD7`** | **ZERO** *(required for primary `module`+`--setup` `TOTAL VmRSS ≤ 1 GB`!)* | **YES** *(breaks `module`+`--setup` isolation $\to$ `~1.9 GB` `VmRSS`!)* | **YES** *(+`1,600–2,200` extra LOC, breaks `module`+`--setup`!)* |

**Decision:** Architecture A (Stage 3b+, `73` cells / `392` leaves) strictly dominates Architecture C (fewer leaves, half the Lean code, 1 bridge instead of 2) and is essential to keep `d6sat` 100% decoupled from legacy `CCKP43`/`LD3` so the primary `module`+`--setup` build stays under **`TOTAL VmRSS ≤ 1 GB`** (while the 56 tail leaves `n = 25..30` are all `0`-cut `< 0.1 s`). Stage 4 (`n' ≤ 24`) is retained solely as Fallback F2 (which would require porting its `CCKP43`+TB slice to `module` mode or invoking the `2000 MB` exception).

---

## (3) Encoding Changes vs. $\Delta = 5$ (`CNFC6_D5`) — Exact Definitions & Soundness Proofs

```lean
inductive LeafModeD6 where
  | unsplit : LeafModeD6
  | light (k11 k10 k01 : ℕ) (useT2m : Bool) : LeafModeD6
  | r12Light : LeafModeD6
```

**Canonical Clause Concatenation Order (`[m2]` pinned identically in Lean `cnfD6Gen` and Python `d6_serializer.py`):**
- `unsplit`: `cnfGen n r0 6 21 ++ c6CutClausesD6 n ((unsplitAnchorT1TuplesD6 n r0 ++ p.extraCuts).filter (validC6Tuple n))`
- `light k11 k10 k01 useT2m`: `lightBaseCNF n r0 6 21 k11 k10 k01 ++ s11BridgeClausesD6 n r0 k11 k10 k01 ++ c6CutClausesD6 n ((profAnchorC6TuplesD6 n r0 k11 k10 k01 useT2m ++ p.extraCuts).filter (validC6Tuple n))`
- `r12Light`: `lightBaseCNF n 12 6 21 0 5 5 ++ b1ZeroClausesD6 n 12 ++ c6CutClausesD6 n ((profAnchorC6TuplesD6 n 12 0 5 5 false ++ p.extraCuts).filter (validC6Tuple n))`

### 3.1 `not2a` — Global Removal of Cubic `T2a` Anchor Cuts
- `T2a` (`(z, a, o1, o2, o3, b)`, $\Theta(|N_z|^2 |O|^3)$) is removed on all 392 leaves (`unsplit` emits `T1` only; `light`/`r12Light` emit `T1 + T2b + (if useT2m then T2m else [])`). Dropping clauses strictly weakens the CNF $\implies$ trivially sound.

### 3.2 Selective `T2m` — Anchor-`O`-`S`-`O` 6-Cycle Cuts (`useT2m := (k11 == 0 ∧ n ≤ 24)`)
- For $z \in \{0, 1\}$, $a < b \in N_z$, distinct $o_1, o_2 \in O = [r_0, n)$, and $c \in S \setminus \{a, b\}$, emit `(z, a, o1, c, o2, b)`. Enabled **iff `mode = light ∧ k11 == 0 ∧ n ≤ 24`** (and **`[m4]` explicitly `false` on `r12Light` everywhere**, matching `n ≤ 13 ⇒ |O| ≤ 1`).
- Soundness: Passed through `filter (validC6Tuple p.n)` and discharged directly by `c6CutClausesD6_sound` (every emitted tuple has 6 pairwise distinct vertices $< n$ across $\{0, 1\} \sqcup S \sqcup O$).

### 3.3 `S11` — Clean 4-Block Disjoint Binary Bridge Clauses (`k11 ≥ 1`) (`[m2]`)
- **Definition (`s11BridgeClausesD6 n r0 k11 k10 k01`):** With $S_{11} = [2, 2+k_{11})$, $S_{10} = [2+k_{11}, 2+k_{11}+k_{10})$, $S_{01} = [2+k_{11}+k_{10}, r_0)$, and $O = [r_0, n)$, emit $[\neg \text{eLit } n\, o\, a,\, \neg \text{eLit } n\, o\, b]$ for each $o \in O$ over the four pairwise-disjoint blocks: (1) `k11 ≥ 1`: $S_{10} \times S_{01}$; (2) `k11 ≥ 2`: $S_{10} \times S_{11}$; (3) `k11 ≥ 2`: $S_{01} \times S_{11}$; (4) `k11 ≥ 3`: $\text{orderedPairs}(S_{11})$ ($a < b$). Verified `0` duplicates across all `43/43` profiles.
- **Exact Signature & Soundness (`[m2]`):** `lightBaseCNF_sound` retains its exact PR #152 signature (no `hC6`), while `s11BridgeClausesD6_sound` takes `sw : ProfileSortedWitness Δ T` and **`hC6 : C6Free sw.G'`**, exhibiting $s^* \in S_{11} \setminus \{a, b\}$ (`s* = 2` in Block 1; `if b = 2 then 3 else 2` in Blocks 2–3; pigeonhole in `{2, 3, 4}` in Block 4) to form the simple $C_6$ `(0, s*, 1, b', o, a')`, contradicting `c6Free_not_cycle6 hC6`. `cnfD6_sat_of_sorted` composes `lightBaseCNF_sound`, `s11BridgeClausesD6_sound` (transferred via `evalCNF_congr_lt` since all literals have var `< baseTop sw.n'`), and `c6CutClausesD6_sound` in exact concatenation order.

### 3.4 `(e1)` — Generic $P_3$-Free $O$ (`r0 ≥ Δ + 3 = 9`)
- Already formally proved for arbitrary `{Δ T : ℕ}` in frozen `OPathFreeD5.lean:417-762` (`c6free_O_edge_dichotomy`, `c6free_O_P3_unique_nbr`, `no_P3_in_O_of_c6Free`, `c6free_deg_O_le_one`): every $o \in O$ has $\deg_O(o) \le 1$ and $\deg_S(o) \ge (r_0 - \Delta) - 1$.

### 3.5 `(e2)` — Constant $|O|$ Bounds for $r_0 \in \{10, 11, 12\}$ (`112 → 85` Cells)
- Reusable helpers on `sw : ProfileSortedWitness Δ T` with `C6Free sw.G'`:
  - **Lemma `(e2-i)` (`t2m_common_nbr_dichotomy`):** Distinct $o_1, o_2 \in O$ sharing $c \in S$ cannot have distinct $a \in (N(o_1) \cap A_z) \setminus \{c\}$ and $b \in (N(o_2) \cap A_z) \setminus \{c\}$ (else $z - a - o_1 - c - o_2 - b - z$ is a $C_6$).
  - **Lemma `(e2-ii)` (`s11_nbr_trichotomy`):** Set-level corollary of `s11BridgeClausesD6_sound` ($k_{11}=1$: $\subseteq A_0$ or $\subseteq A_1$; $k_{11}=2$: $\subseteq S_{10}, S_{01}$, or $S_{11}$; $k_{11} \ge 3$: $\subseteq S_{10}, S_{01}$, or singleton in $S_{11}$).
- Steps 1–3 prove `E(G'[O]) = ∅` for $r_0 \in \{10, 11, 12\}$; $r_0 = 12 \implies |O| \le 1$ ($n' \le 13$); $r_0 \in \{10, 11\} \implies |O| \le 2$ ($n' \le 12, 13$) and $k_{11} \ge 2 \implies |O| = 0$ (`(2,3,3) → n' = 10`). Independently confirmed tight and `UNSAT` at `|O| = cap + 1` on `7/7` profiles in `/tmp/d6crit2/check_item1_math.py`.

### 3.6 `(e2-r9)` — Exact Per-Profile $|O|$ Caps at $r_0 = 9$ (`85 → 73` Cells, `108 → 21` `r0 = 9` Leaves)
- On `sw : ProfileSortedWitness 6 21` with `C6Free sw.G'`, `sw.r₀ = 9`, `sw.k01 ≤ sw.k10`:
  `(0,4,3) → |O| ≤ 5`; `(0,5,2) → |O| ≤ 4`; `(1,4,2) → |O| ≤ 3`; `(1,3,3) → |O| ≤ 2`; `(2,3,2) → |O| ≤ 1`; `(3,2,2) → |O| = 0`.
- Proof: `(e1)` splits $O = O_{\text{match}} \sqcup O_{\text{iso}}$; `reduced_defect_inequality` + `w.houtside_to_S` (verified strictly necessary in `CRITIQUE_D6` §1.3!) forces matched edges to have disjoint $\ge 2$-subsets inside $S_{10}$ ($k_{10} \ge 4$), so `O_match = ∅` for `k10 ≤ 3`, and a `2×2` matching $\to C_6$ gives `|O_match| ≤ 2`; combining with `(e2-i)`, `(e2-ii)`, and two-anchor mixed-vertex disjointness yields all 6 exact caps (independently confirmed tight and `UNSAT` at `cap + 1` on `6/6` profiles in `/tmp/d6crit2/check_item1_math.py`).

### 3.7 `r12Light` (`r0 = 2Δ = 12`) (`[m4]`)
- `lightBaseCNF n 12 6 21 0 5 5 ++ b1ZeroClausesD6 n 12 ++ c6CutClausesD6 n ((profAnchorC6TuplesD6 n 12 0 5 5 false ++ p.extraCuts).filter (validC6Tuple n))` (`useT2m := false` pinned everywhere). Soundness follows verbatim from generic `reduced_regular_at_two_delta` (`BoundsD5.lean:16-41`) + `b1ZeroClausesD6_sound`.

---

## (4) Per-Job Memory, Disk, and Time Table (Corrected Calibration, Patched Runner, Dynamic Sharding)

### 4.1 Exact PR #152 `cake_lpr` RSS Calibration (`[m3]` Corrected) & Full 392-Leaf Scan Projections

Fitting all **180 measured leaves** of PR #152 (`d5_batch/manifests/lean_cert_manifest.json`, verified in `/tmp/d6crit2/scan_all_392_pysat.py`) yields the exact linear law (**`R² = 0.9982`**, max absolute error **`11.9 MB`** across all 180 leaves):
$$\text{cake\_rss\_mb} = 11.41 + 1.97 \times \frac{\text{nclauses}}{1000} + 57.66 \times \text{lrat\_MiB}.$$

Corrected PR #152 benchmark rows (`[m3]` fixing the two profile misattributions from `PLAN_D6.md` §4.1):

| Calibration Leaf ($\Delta = 5, T = 16$) | Clauses | PySAT Conflicts | Measured LRAT (MiB) | MiB / 10k Conf | Measured `cake_lpr` RSS |
|---|---:|---:|---:|---:|---:|
| `n16_r9_p0_4_3_t2a` *(D5 worst outlier)* | `14,463` | `82,087` | `15.52 MiB` | `1.89` | **`935.9 MB`** |
| `n14_r8_p2_2_2_t2a` *(D5 #2 peak RSS)* | `9,344` | `24,477` | `4.73 MiB` | `1.93` | **`295.9 MB`** |
| `n15_r8_p0_4_2_t2a` *(D5 hard mid-band)* | `10,504` | `30,915` | `3.89 MiB` | `1.26` | **`251.9 MB`** |
| `n14_r8_p0_4_2_t2a` *(D5 mid cut leaf)* | `8,572` | `18,457` | `1.84 MiB` | `1.00` | **`143.0 MB`** |
| `n20_r8_p2_2_2_t2a` *(D5 max-clause tail)* | `34,504` | `1,313` | `0.75 MiB` | `5.75` *(unit-prop floor)* | **`135.0 MB`** |
| `n20_r8_p0_3_3_t2a` *(D5 large-clause tail)* | `25,240` | `3,492` | `~0.68 MiB` | `1.95` | **`108.0 MB`** |

**Full 392/392-Leaf Stage 3b+ Stress Projection (from `/tmp/d6crit2/scan_392_results.json`, conservative `1.6–2.5 MiB / 10k conf`):**
- **Global hardest conflict leaf:** `(15, 8)(0, 5, 1)` (`11,246` base cl, `550` raw cuts, `16,585` conf) $\implies$ est. `2.65–4.15 MiB` LRAT $\implies$ **`187–273 MB` `cake_lpr` RSS** (with `2×` standalone-CaDiCaL variance buffer: `≤ 460 MB`, well below the `800 MB` hard cap).
- **Global hardest `0`-cut leaf:** `(19, 8)(0, 5, 1)` (`20,222` base cl, `0` cuts, `15,681` conf) $\implies$ est. `2.51–3.92 MiB` LRAT $\implies$ **`196–277 MB` `cake_lpr` RSS**.
- **Global max-clause tail leaf:** `(30, 8)(4, 1, 1)` (`52,081` base cl, `useT2m=false`, `80` conf, `0` cuts) $\implies$ est. `0.8–2.0 MiB` LRAT (incl. unit-prop floor) $\implies$ **`160–230 MB` `cake_lpr` RSS**.
- **Global max-raw-cut leaf:** `(14, 7)(0, 5, 0)` (`7,818` base cl, `1,090` raw cuts, `13,771` conf) $\implies$ est. `2.20–3.44 MiB` LRAT $\implies$ **`154–225 MB` `cake_lpr` RSS**.
- **Total 392-leaf storage on `/tmp/D6SAT/`:** `~126 MiB` `.cnf` (`6.18M` clauses $\times 20.3$ B $\times 1.05$), `~130–230 MiB` cumulative uncompressed LRAT (**transient: 1 leaf at a time $\le 15$ MiB**), **`~53–95 MiB` persistent `.lrat.xz`** (at PR #152's measured `40.8%` `xz -1` ratio), plus `~35–55 MiB` `.olean` outputs $\implies$ **peak `/tmp/D6SAT/` total `~250–350 MiB` (`< 0.3%` of `117 GiB` free)**.

### 4.2 Per-Job Memory, Disk, and Wall-Time Table (`Stage 3b+`, 73 Cells / 392 Leaves)

All heavy jobs run **strictly sequentially (1 heavy job at a time)** sharing `/tmp/strc6_lean.lock`:
- SAT/`drat-trim`/`cake_lpr_safe` jobs run through **patched `STRC6/d6sat/run_low_d6.sh`** (`[B1]` — NOT `run_low_d5.sh`, after applying `RUNNER_REVIEW.md` `B1, M1–M4, m1–m4` in Gate 0R; logs to `/tmp/D6SAT/run_low_d6.log`, zero writes to `d5_batch/` or `/workspace`, integer-validated `MAXWAIT` $\to$ `rc = 75`).
- Lean compile/emit jobs run through **`STRC6/run_low_lean_candidate_v3.sh`** (`need_anon = 400–600` MB).

| Phase / Job Group | Leaves | Runner & `need_MB` | Peak Process RSS (Est.) | Peak `/tmp/D6SAT` Disk (Transient / Persistent) | `/workspace/STRC6/d6sat` Disk | Est. Wall Time |
|---|---:|---|---:|---:|---:|---:|
| **Gate 0R: Patch `run_low_d6.sh` & 5 Smoke Tests** | — | isolated `/tmp` tests | `< 30 MB` | `< 1 MB` | `< 5 KB` (`run_low_d6.sh`) | `~1 min` |
| **Gate 0A (MANDATORY): Realistic ~300-LOC `module`+`--setup` Calibration** | — | `run_low_lean_candidate_v3.sh 600` | **`VmRSS ≤ 960 MB`** (`RssAnon ≤ 260 MB`) | `/tmp/D6PILOT/olean < 5 MB` | `0 MB` | `~0.5 min` |
| **Gate 0B: 18-Job Ordered Pilot** (5 SAT ctrls + 13 UNSAT LRAT+`cake_lpr`, `/tmp/D6PILOT`) | 18 | `run_low_d6.sh` (`250–1200`, §6) | SAT `< 120 MB`; **`cake_lpr ≤ 280 MB`** (buf `≤ 460 MB`) | Transient `< 10 MB`; `.lrat.xz ~12–22 MB` | `< 0.1 MB` (JSON report) | `~1.5–3 min` |
| **Phase 1A: Base Lean Modules** (Primary `module`+`--setup`: `CNFSemantics` + `CNFCore` + `Core/*` + `Bounds`/`ProfileSort`/`E2`/`Reduce`/`Bridge`/`HairyK5`) | — | `run_low_lean_candidate_v3.sh 600` | **`VmRSS ≤ 955 MB`** (`RssAnon ≤ 265 MB`; pure-`Init` `VmRSS ≤ 320 MB`) | `/tmp/D6SAT/olean ~25–35 MB` | `~0.25 MB` (`.lean`) | `~2–3.5 min` |
| **Phase 1B: CEGAR + `drat-trim` Cut Pruning** (all 392 leaves, hardest-first) | 392 | `run_low_d6.sh 600` (or `300` for tiny) | PySAT `< 100 MB`; `cadical`/`drat-trim < 200 MB` | Transient 1 leaf `< 10 MB`; `leaf_cache.json ~5 MB` | `0 MB` | `~4–9 min` |
| **Phase 1C: Dynamic Sharded `CutsD6_s01..sNN`** (`[M2]` `~36–40` shards, **`≤ 400` core cuts & `≤ 60` leaves/shard**) + `LeavesD6_*` + `EmitCore` + `SoundnessC6_D6_*` | 392 | `run_low_lean_candidate_v3.sh 600` | `Cuts`/`Leaves_Data`: **`VmRSS ≤ 330 MB`** (`RssAnon ≤ 180 MB`); `Soundness`: **`VmRSS ≤ 930 MB`** (`RssAnon ≤ 210 MB`) | `/tmp/D6SAT/olean +~15–25 MB` (each `CutsD6_*` `≤ 1.4 MiB`) | `~0.5 MB` (`.lean` cut tables) | `~1.5–3 min` |
| **Phase 1D: Sharded Plain Pure-`Init` Lean DIMACS Emission + 392/392 SHA-256 Parity** (`~36–40` tiny emitters) | 392 | `run_low_lean_candidate_v3.sh 400` | **`VmRSS ≤ 540 MB`** (`RssAnon ≤ 210 MB`; plain non-`module` pure-`Init`, avoids Pitfall B) | `/tmp/D6SAT/cnf_lean/ ~126 MiB` | `< 0.1 MB` (`lean_cnf_sha256.txt`) | `~0.8–1.5 min` |
| **Phase 2 (`r0 = 6` unsplit, `n = 7..22`)** | 16 | `run_low_d6.sh 800` | SAT `< 90 MB`; `cake_lpr ≤ 220 MB` | 1 raw `.lrat ≤ 4 MB`; `.xz ~4–8 MB` | manifest entries | `~0.5–1 min` |
| **Phase 2 (`r0 = 7` unsplit, `n = 7..11, 22..26`)** | 10 | `run_low_d6.sh 800` | SAT `< 110 MB`; `cake_lpr ≤ 250 MB` | 1 raw `.lrat ≤ 4 MB`; `.xz ~3–6 MB` | manifest entries | `~0.3–0.8 min` |
| **Phase 2 (`r0 = 7` split, `n = 12..21`)** | 120 | `run_low_d6.sh 1000` | SAT `< 100 MB`; `cake_lpr ≤ 280 MB` | 1 raw `.lrat ≤ 5 MB`; `.xz ~18–35 MB` | manifest entries | `~2–6 min` |
| **Phase 2 (`r0 = 8` mid, `n = 8..24`)** | 153 | `run_low_d6.sh 1200` | SAT `< 130 MB`; `cake_lpr ≤ 300 MB` (buf `≤ 460 MB`) | 1 raw `.lrat ≤ 6 MB`; `.xz ~24–42 MB` | manifest entries | `~4–12 min` |
| **Phase 2 (`r0 = 8` tail, `n = 25..30`, `useT2m=false`)** | 54 | `run_low_d6.sh 1200` | SAT `< 150 MB`; `cake_lpr ≤ 250 MB` | 1 raw `.lrat ≤ 3 MB`; `.xz ~4–10 MB` | manifest entries | `~1–3 min` |
| **Phase 2 (`r0 = 9`, `(e2-r9)`, `n = 9..14`)** | 21 | `run_low_d6.sh 800` | SAT `< 80 MB`; `cake_lpr ≤ 180 MB` | 1 raw `.lrat ≤ 3 MB`; `.xz ~1–3 MB` | manifest entries | `~0.3–1 min` |
| **Phase 2 (`r0 = 10..12`, `(e2)`, `n = 10..13`)** | 18 | `run_low_d6.sh 600` | SAT `< 80 MB`; `cake_lpr ≤ 100 MB` | 1 raw `.lrat ≤ 1 MB`; `.xz ~0.3–1 MB` | manifest entries | `~0.2–0.5 min` |
| **Phase 3: Independent Re-Encode** (Totalizer + suffix-SB2: 392 + 3 mirrors + 5 SAT ctrls) | 400 | `run_low_d6.sh 1200` | SAT `< 160 MB`; `cake_lpr ≤ 350 MB` | Transient 1 leaf `< 10 MB` (deleted per leaf!) | `< 0.5 MB` (`reenc_manifest.json`) | `~10–25 min` |
| **Phase 4: Fresh Independent Audit** (cold `/tmp/D6AUDIT` rebuild + 392 re-emit + shard-symbol check + 392 LRAT replay + 10 tamper) | 392 | `run_low_lean_candidate_v3.sh 600` + `run_low_d6.sh 1200` | Lean per §5.2; `cake_lpr ≤ 350 MB` | Transient `/tmp/D6AUDIT < 220 MB` (deleted at end) | `< 0.1 MB` (`AUDIT_D6.md`) | `~8–15 min` |
| **Grand Total** | **392** | **1 heavy job at a time (`/tmp/strc6_lean.lock`)** | **Lean per §5.2; `cake_lpr ≤ 460 MB` (cap `800 MB`)** | **Peak `/tmp`: `~250–350 MiB` (`< 0.3%` of `117 GiB`)** | **`< 5 MB` (cap `25 MB`; `0` W=29 reserve)** | **`~35–80 min`** |

### 4.3 Mandatory Disk, Dynamic-Sharding, and Manifest Protocol
1. **Zero large artifacts on `/workspace`:** `STRC6/d6sat/` stores ONLY `.lean` sources, Python drivers, `run_low_d6.sh`, markdown reports, and SHA-256/JSON manifests (`< 5 MB`; driver aborts if `STRC6/d6sat/` $\ge 25$ MB or `/workspace` free $< 18.0$ GiB).
2. **Dynamic `CutsD6_*` Auto-Sharding (`[M2]`):** The full 392-leaf PySAT scan revealed `21,966` raw cuts (`~10,322` est. core cuts at PR #152's `47%` core ratio), which would have breached `PLAN_D6.md`'s 450-cut cap on 6/10 fixed shards (up to `~3,572` est. core cuts in `r7_12_16`). Therefore Phase 1C MUST dynamically pack leaves sequentially within each band into shards `CutsD6_s01..sNN` satisfying **BOTH `≤ 400` `drat-trim` core cuts AND `≤ 60` leaves per shard**. If any individual leaf (e.g., `(14,7)(0,5,0)` at `1,090` raw / `~513` est. core cuts, `(15,7)(0,5,0)` `~493`, `(15,6)` `~447`, `(17,8)(0,5,1)` `~447`) individually exceeds `400` core cuts, Phase 1C automatically splits that leaf's `extraCuts` into `≤ 400`-cut sub-modules `CutsD6_s<k>a`, `CutsD6_s<k>b` concatenated via `++` when constructing its `LeafD6` record. Expected shard count at `47%` core ratio: **`~36–40` tiny pure-`Init` modules** (`≤ 400` core cuts, `≤ 1.4 MiB` `.olean`, `RssAnon ≤ 160 MB`, `VmRSS ≤ 510 MB` legacy / `≤ 310 MB` `module`+`--setup`).
3. **Immediate compression & raw-LRAT deletion on `/tmp`:** Per leaf: `cadical` (no `-t`) $\to$ `cake_lpr_safe` (`rc == 0` AND `stdout.strip().endswith("s VERIFIED UNSAT")`) $\to$ `xz -1` to `/tmp/D6SAT/lrat_xz/<leaf_id>.lrat.xz` $\to$ record SHA-256 $\to$ `rm -f /tmp/D6SAT/lrat/<leaf_id>.lrat`. Atomic `.tmp → os.replace` checkpoints + immediate `SAT_STOP` guard on any `T = 21` SAT hit.

---

## (5) Sharded Lean Architecture (`TOTAL VmRSS ≤ 1 GB`: Primary `module`+`--setup` Design & Fallback F3) (`[B2]`, `[M1]`, `[M2]`, `[m1]`, `[m4]`, `[m5]`)

### 5.1 Locked User Memory Policy (`TOTAL VmRSS ≤ 1 GB`) & Quantitative Basis

- **Locked User Policy (Decision Confirmed):** *"Every Lean module `≤ 1 GB` **TOTAL `VmRSS` (including file-backed Mathlib `.olean`/`.ir` mappings)**; `2000 MB` only if the planner and the builder both conclude a module truly cannot go lower; above `2 GB` goes back to the user."*
- **Primary Empirical Basis (`CRITIQUE_D6` §2.1–2.2):**
  1. In legacy (non-`module`) Lean `v4.33.1`, any file importing `SimpleGraph.Basic` maps all 5 parts (`.olean`, `.olean.private`, `.olean.server`, `.ir.sig`, `.ir`) totaling `1,626–2,126 MiB`, creating an irreducible `~1.50–1.70 GiB` clean `RssFile` floor (`total VmRSS ~1,840–2,040 MB` for small modules, and `2,176–2,190 MB` > `2 GB` for cold audit rebuilds of frozen `OPathFreeD5`/`ProfileSortD5`), even though `RssAnon + RssShmem` stays low (`120–516 MB`, `median 184 MB` across `493` live `rc=0` builds in [`STRC6/run_low_lean.log`](file:///workspace/research/STRC6/run_low_lean.log)).
  2. Pinned Mathlib `v4.33.1` (`[m5]` verified) has **`8,241 / 8,311` (`99.16%`)** `module`-enabled `.lean` files, **`0 / 1,398`** non-`module` files in our transitive closure, and **`0`** public `import all` edges. Compiling with `module` + `public import` + `--setup` JSON (omitting `.olean.private`/`.olean.server`) cuts mapped disk `~3×` (`Init`: `370.8 → 112.1 MiB`; `SimpleGraph.{Basic,Finite,DegreeSum}+Sym2+Finset/Fintype.Card`: `1,626 → 558 MiB`; `+Ring/Zify/Linarith`: `1,907 → 645 MiB`; `+LineGraph/Metric`: `1,645 → 563 MiB`).
  3. **Consequence:** Under the user's locked `TOTAL VmRSS ≤ 1 GB` rule, **`module` + `--setup` is the PRIMARY architecture** for every Mathlib-importing module (`755–955 MB` total `VmRSS`, `140–265 MB` `RssAnon+Shmem`), paired with a pure-`Init` (zero Mathlib) CNF/Cuts/Emit layer (`210–540 MB` total `VmRSS`, `80–210 MB` `RssAnon+Shmem`). **Legacy Design S1** is retained strictly as documented **Fallback F3**, which can ONLY be invoked if Gate 0A demonstrates a hard blocker in `module`+`--setup`, requires planner + builder mutual agreement under the **`≤ 2000 MB`** exception on each module `≤ 2,000 MB`, and **must go back to the user** for any module exceeding `2,000 MB` (notably `BoundsD6`/`E2Bounds_D6` upper edge `2,020–2,040 MB` and cold upstream rebuilds of `OPathFreeD5`/`ProfileSortD5` at `2,176–2,190 MB`).

| Architecture Role | Build Mode | Est. Peak `RssAnon+Shmem` | Est. Peak Total `VmRSS` | Policy Status (`TOTAL VmRSS`) | Hand-Written Mathlib LOC |
|---|---|---:|---:|---|---:|
| **PRIMARY DESIGN** | **Pure-`Init` Data/Cuts/Emit + `18` `module`+`--setup` Mathlib modules** *(Pitfalls A–C fixed, Gate 0A mandatory)* | `≤ 265 MB` | **`≤ 540 MB`** (Init) / **`755–955 MB`** (Mathlib) | **Meets `≤ 1 GB` `TOTAL VmRSS` on 100% of modules** (validated live by Gate 0A!) | `~5,550` LOC *(incl. `~1,980` `Core/` + `~740` `ProfileSortD6_*` + `~600` `CNFSemantics_D6`)* |
| **FALLBACK F3 ONLY** *(if `module`+`--setup` hits hard blocker)* | **Legacy Design S1** *(Pure-`Init` Data/Cuts/Emit + `8` small legacy Mathlib modules reusing frozen `v2_B4/` + `d5_lemmas/` via `CNFBridge_D6`)* | `≤ 280 MB` *(upstream cold audit `≤ 340 MB`)* | `≤ 540 MB` (Init) / **`1,840–2,040 MB`** (new Mathlib) / **`2,176–2,190 MB`** (cold audit of `OPathFreeD5`/`ProfileSortD5`) | **Requires `≤ 2000 MB` planner+builder both-agree exception**; **above `2 GB` (`> 2,000 MB`) goes back to the user!** | `~1,700` LOC |

### 5.2 Complete Per-Module Specification (Every Lean Module: `RssAnon` AND `VmRSS`)

#### Part A — Pure-`Init` CNF, Dynamic Cut Shards, Leaf Data, and Emitters (Zero Mathlib — `TOTAL VmRSS ≤ 540 MB`)

*(All `.olean` outputs live strictly under `/tmp/D6SAT/olean/`. Note `[m1]`: `leafIdD6` is defined inside `CNFCore_D6`. Note Pitfall B fix: `EmitCore_D6` and all `EmitC6_D6_s01..sNN` are ALWAYS plain non-`module` pure-`Init` files so `#eval` runs natively with zero `meta import` overhead and `TOTAL VmRSS ≤ 540 MB`!)*

| # | Module (`D6SAT.*`) | Mode (`module` vs Plain) | Scope & Key Exports | Est. LOC | Est. `RssAnon+Shmem` | Est. Total `VmRSS` (Primary) | Est. Total `VmRSS` (Legacy / Plain) |
|---:|---|---|---|---:|---:|---:|---:|
| A0 | `CNFSemantics_D6` | **`module`+`--setup`** *(Primary; dropped in Fallback F3)* | Pure-`Init` `atMostSeq`, `atLeastSeq`, `lexGeEnc`, `chainBlocks` + full iff soundness proofs (`@[expose] public section`, pure `Init` `match`/`split`/`simp`/`omega`) | ~600–700 | `110–165 MB` | **`235–315 MB`** | `420–515 MB` |
| A1 | `CNFCore_D6` | **`module`+`--setup`** *(Plain in F3)* | Pure-`Init` `Lit`, `Clause`, `CNF`, `evalLit/Clause/CNF`, `ValidLit/CNF`, `eVar`, `cVar`, `baseTop`, `cpairs`, `coreClauses`, `cnfGen`, `C6Tuple`, `validC6Tuple`, `c6CutClauses`, `profileUnitClausesD6`, `b1ZeroClausesD6`, `s11BridgeClausesD6` (4-block disjoint), `profAnchorC6TuplesD6` (`not2a` + sel-`T2m`), `LeafModeD6`, `LeafD6`, **`leafIdD6` (`[m1]`)**, `cnfD6Gen` (`[m2]` exact order), `cnfD6`, `cnfD6NumVars`, `cnfD6_valid` (`@[expose] public section`) | ~300–380 | `110–170 MB` | **`240–320 MB`** | `430–520 MB` |
| A2 | `CutsD6_s01..sNN` **`(~36–40` dynamic shards `[M2]`)** | **`module`+`--setup`** *(Plain in F3)* | Auto-generated `drat-trim` pruned `extraCuts` strictly **`≤ 400` core cuts AND `≤ 60` leaves/shard** (single `> 400`-cut leaves split into `a`/`b` sub-chunks concatenated via `++`), `leavesD6_s<k>`, `_length : rfl` (`@[expose] public section`) | ~30–180 each | `80–160 MB` | **`210–310 MB`** | `390–510 MB` |
| A3 | `LeavesD6_Data` | **`module`+`--setup`** *(Plain in F3)* | Concatenates all `leavesD6_s01..sNN` into `leavesD6List` (`length = 392`), `leavesD6List_valid_params`, `cnfD6List_valid`, `leafMatchesTuple`, per-shard `rfl` key-coverage tables, pairwise distinct `leafIdD6` (`[m1]`, `@[expose] public section`) | ~220–260 | `120–180 MB` | **`250–330 MB`** | `440–530 MB` |
| A4 | `EmitCore_D6` | **Plain non-`module` `Init`** *(Pitfall B fix!)* | `clauseToLineD6`, `writeDIMACSStream`, `emitShardD6` (streaming `IO.FS.Handle.putStrLn` directly on `cnfD6Gen p 6 21`) | ~70 | `80–120 MB` | **`380–460 MB`** | `380–460 MB` |
| A5 | `EmitC6_D6_s01..sNN` **`(~36–40` tiny emitters)** | **Plain non-`module` `Init`** *(Pitfall B fix!)* | Each 15-line file imports ONLY `EmitCore_D6` + 1 single `CutsD6_s<k>` and runs `#eval emitShardD6 leavesD6_s<k>` to `/tmp/D6SAT/cnf_lean/` (`≤ 60` leaves / `≤ 400` cuts loaded per run!) | ~15 each | `110–210 MB` | **`410–540 MB`** | `410–540 MB` |

#### Part B — Mathlib-Importing Modules: Primary `module`+`--setup` Design (B1) & Documented Fallback F3 Legacy S1 (B2)

##### B1. PRIMARY DESIGN — `module` + `--setup`: `18` Small Self-Contained `module`-Native Mathlib Modules (`TOTAL VmRSS ≤ 1 GB`)

*(Every module below uses `module`, `public import`, **`@[expose] public section`** [Pitfall A fix], `--setup=/tmp/D6SAT/setup/<Mod>.json` omitting `.olean.private`/`.olean.server`, `-j1 -M 1400 -s 65536 -DElab.async=false`, and `≤ 360` LOC, built via `run_low_lean_candidate_v3.sh 600`. Zero edits to frozen `v2_B4/` or `d5_lemmas/`. Note `[M1]` fixed order: `ProfileSortD6_Stage1`/`Stage3` sit strictly BEFORE `E2Helpers_D6`/`E2Bounds_D6`/`ReduceD6`. Note Pitfall C fix: `Core.Budget` split into `Core.Budget_A` + `Core.Budget_B` `≤ 220` LOC each, and `SoundnessC6_D6_Mathlib` omits `Ring`/`Zify`/`Linarith`!)*

| # | Primary Module (`D6SAT.*`) | Mathlib Import Tier (Mapped Disk `--setup`) | Scope & Key Exports (w/ `@[expose] public section`) | Est. LOC | Est. `RssAnon+Shmem` | Est. Total `VmRSS` (`module`+`--setup`) | Policy Status (`TOTAL VmRSS`) | Fallback F3 Equivalent |
|---:|---|---|---|---:|---:|---:|---|---|
| M1 | `Core.Reduction` | `SimpleGraph.{Basic,Finite,DegreeSum}`, `Sym2`, `Finset/Fintype.Card` (`558 MiB`) | `MaxDegreeLe`, `StrongAdj`, `IsStrongClique`, `C6Free`, `ReducedWitness`, `strong_clique_reduction_c6` | ~360 | `170–235 MB` | **`770–900 MB`** | **`≤ 1 GB` OK** | frozen `v2_B4/Reduction.lean` |
| M2 | `Core.Budget_A` *(Pitfall C split)* | `+ Ring/Zify/Linarith` (`645 MiB`) | `S_set`, `O_set`, `k11_count`, `reduced_defect_inequality`, `reduced_min_degree`, `reduced_regular_at_two_delta` | ~220 | `160–225 MB` | **`820–950 MB`** | **`≤ 1 GB` OK** *(verify Gate 0A)* | frozen `v2_B4/Lemmas6` + `BoundsD5` |
| M3 | `Core.Budget_B` *(Pitfall C split)* | `+ Ring/Zify/Linarith` (`645 MiB`) | `lemma3_master_budget`, `lemma4_b_all_eq`, `lemma4_O_bound` | ~220 | `160–230 MB` | **`820–955 MB`** | **`≤ 1 GB` OK** *(verify Gate 0A)* | frozen `v2_B4/Lemmas6` |
| M4 | `Core.SortedWitness` | `Mathlib-Basic` (`558 MiB`) | `SortedWitness`, `baseAssign`, `sorted_witness_sat_cnfGen_base` (directly on pure-`Init` `CNFCore_D6` + `CNFSemantics_D6`) | ~360 | `180–255 MB` | **`800–940 MB`** | **`≤ 1 GB` OK** | frozen `v2_B4/Soundness` + `CNFBridge_D6` |
| M5 | `Core.OPathFree` | `Mathlib-Basic` (`558 MiB`) | Generic `(e1)`: `c6free_O_edge_dichotomy`, `c6free_O_P3_unique_nbr`, `no_P3_in_O_of_c6Free`, `c6free_deg_O_le_one` | ~360 | `185–265 MB` | **`810–950 MB`** | **`≤ 1 GB` OK** | frozen `d5_lemmas/OPathFreeD5` |
| M6 | `Core.Swap01` | `Mathlib-Basic` (`558 MiB`) | Generic `(a1)`: `swap01Witness`, `orientAnchorDeg`, `orientAnchorDeg_spec` | ~260 | `155–215 MB` | **`765–885 MB`** | **`≤ 1 GB` OK** | frozen `d5_lemmas/Swap01D5` |
| M7 | `BoundsD6` | `Mathlib-Basic` (`558 MiB`) | `casesD6` (`151` cells), `mem_casesD6_iff`, `lemma4_bounds_6_21` | ~200 | `165–230 MB` | **`780–915 MB`** | **`≤ 1 GB` OK** | F3-S2 `BoundsD6` |
| M8 | `ProfileSortD6_Stage1` **`[M1]`** | `Mathlib-Basic` (`558 MiB`) | `profiles6`, `mem_profiles6_iff`, `ProfileStage1Witness`, `sort_stage1_inv` (`SB1`) | ~340 | `180–255 MB` | **`805–945 MB`** | **`≤ 1 GB` OK** | frozen `d5_lemmas/ProfileSortD5` |
| M9 | `ProfileSortD6_Stage3` **`[M1]`** | `Mathlib-Basic` (`558 MiB`) | `ProfileSortedWitness`, `sort_stage3_inv` (`SB2`) ONLY *(does NOT import `E2Bounds_D6`!)* | ~300 | `175–250 MB` | **`800–935 MB`** | **`≤ 1 GB` OK** | frozen `d5_lemmas/ProfileSortD5` |
| M10 | `E2Helpers_D6` **`[M1]`** | `Mathlib-Basic` (`558 MiB`) | Imports `Core.OPathFree` + `ProfileSortD6_Stage3`: `(e2-i)`, `(e2-ii)`, two-anchor mixed disjointness, `|O_match| ≤ 2` | ~320 | `180–255 MB` | **`805–945 MB`** | **`≤ 1 GB` OK** | F3-S3 `E2Helpers_D6` |
| M11 | `E2Bounds_D6` **`[M1]`** | `Mathlib-Basic` (`558 MiB`) | Imports `E2Helpers_D6`: `(e2)` (`r0∈{10..12}`) + `(e2-r9)` caps `(5,4,3,2,1,0)` + `casesD6C6` (`73` cells) | ~340 | `185–260 MB` | **`815–955 MB`** | **`≤ 1 GB` OK** | F3-S4 `E2Bounds_D6` (part 1) |
| M12 | `ReduceD6` **`[M1]`** | `Mathlib-Basic` (`558 MiB`) | Imports `BoundsD6`, `Core.Swap01`, `ProfileSortD6_Stage3`, `E2Bounds_D6`: proves `c6free_d6_reduce_and_sort_unordered` | ~140 | `150–205 MB` | **`760–880 MB`** | **`≤ 1 GB` OK** | F3-S4 `E2Bounds_D6` (part 2) |
| M13 | `BridgeD6_Clauses` | `Mathlib-Basic` (`558 MiB`) | `c6CutClausesD6_sound`, `profileUnitClausesD6_sound`, `b1ZeroClausesD6_sound`, `s11BridgeClausesD6_sound` (`[m2]` takes `hC6`) | ~300 | `170–235 MB` | **`790–915 MB`** | **`≤ 1 GB` OK** | F3-S5 `BridgeD6` (part 1) |
| M14 | `BridgeD6_Main` | `Mathlib-Basic` (`558 MiB`) | `lightBaseCNF_sound`, `r12LightBaseCNF_sound`, `LeafCompat`, `cnfD6_sat_of_sorted` | ~200 | `155–215 MB` | **`770–895 MB`** | **`≤ 1 GB` OK** | F3-S5 `BridgeD6` (part 2) |
| M15 | `LeavesD6_Cov` | `Mathlib-Basic` (`558 MiB`) | Imports `LeavesD6_Data`, `BridgeD6_Main`, `ReduceD6`: proves `leavesD6List_covered` | ~160 | `155–215 MB` | **`770–895 MB`** | **`≤ 1 GB` OK** | F3-S6 `LeavesD6_Cov` |
| M16 | `HairyK5_D6_Core` | `Mathlib-Basic` (`558 MiB`) | 15-vertex $H_{3,6}$, `|C| = 20`, `maxDegree ≤ 6`, `IsStrongClique`, `C6Free` (`[m4]` `fin_cases a` on 10 pendant vertices) | ~150 | `150–205 MB` | **`765–885 MB`** | **`≤ 1 GB` OK** | F3-S7 `HairyK5_D6` |
| M17 | `SoundnessC6_D6_Core` | `Mathlib-Basic` (`558 MiB`) | `c6free_6_21_implies_cases_sat`, `c6free_strong_clique_bound_deg6_conditional`, `#print axioms` | ~90 | `140–190 MB` | **`755–865 MB`** | **`≤ 1 GB` OK** | F3-S8 `SoundnessC6_D6` (part 1) |
| M18 | `SoundnessC6_D6_Mathlib` | `Mathlib-Basic + LineGraph + Metric` (`563 MiB`, no `Ring`/`Linarith`!) | Thin Mathlib adapter (`strongAdj_of_lineGraph_edist_le_two`, `c6Free_of_no_isCycle6`, `c6free_strong_clique_bound_deg6_mathlib`, `hairyK5_d6_sharpness`, `#print axioms`) | ~110 | `150–210 MB` | **`780–930 MB`** | **`≤ 1 GB` OK** *(verify Gate 0A)* | F3-S8 `SoundnessC6_D6` (part 2) |

##### B2. DOCUMENTED FALLBACK F3 ONLY — Legacy Design S1 (`8` Small Mathlib Modules; Requires `≤ 2000 MB` Both-Agree Exception & User Escalation Above `2 GB`)

*(Used **ONLY** if mandatory Gate 0A demonstrates an unresolvable toolchain blocker in Lean `v4.33.1` `module`+`--setup` AND both planner and builder formally conclude these modules truly cannot go lower than `~1,840–2,000 MB` total `VmRSS`. Any single module observed `> 2,000 MB` total `VmRSS` — including any cold audit rebuild of frozen `OPathFreeD5`/`ProfileSortD5` at `2,176–2,190 MB` — MUST go back to the user before proceeding.)*

| # | Fallback F3 Module (`D6SAT.*`) | Key Upstream Imports (Read-Only) | Scope & Key Exports | Est. LOC | Est. `RssAnon+Shmem` | Est. Total `VmRSS` (Legacy) | Policy Status (`TOTAL VmRSS`) |
|---:|---|---|---|---:|---:|---:|---|
| F3-S1 | `CNFBridge_D6` *(bridges pure-`Init` to frozen `v2_B4`)* | `CNFCore_D6`, `v2_B4.l149.CNF`, `v2_B4.l149.Soundness` | Proves `D6SAT.cnfGen = Erdos149.cnfGen` and `D6SAT.evalCNF = Erdos149.evalCNF` by `rfl`/structural induction (distinct namespaces), lifting `sorted_witness_sat_cnfGen_base` | ~50 | `150–210 MB` | `1,840–1,940 MB` | Needs `≤ 2000 MB` both-agree exception |
| F3-S2 | `BoundsD6` | `v2_B4.l149.Lemmas6`, `d5_lemmas.BoundsD5` | `casesD6` (`151` cells), `mem_casesD6_iff`, `lemma4_bounds_6_21` | ~200 | `170–240 MB` | `1,890–2,020 MB` | `≤ 2000 MB` exception *(> 2 GB $\to$ user!)* |
| F3-S3 | `E2Helpers_D6` | `d5_lemmas.ProfileSortD5`, `d5_lemmas.OPathFreeD5` | `(e2-i)`, `(e2-ii)`, two-anchor mixed disjointness, `|O_match| ≤ 2` on existing `ProfileSortD5.ProfileSortedWitness` (`[M1]` acyclic!) | ~320 | `180–260 MB` | `1,890–2,010 MB` | `≤ 2000 MB` exception *(> 2 GB $\to$ user!)* |
| F3-S4 | `E2Bounds_D6` | `BoundsD6`, `E2Helpers_D6`, `d5_lemmas.Swap01D5` | `profiles6`, `(e2)`, `(e2-r9)`, `casesD6C6`, `c6free_d6_reduce_and_sort_unordered` | ~350 | `190–270 MB` | `1,910–2,040 MB` | `≤ 2000 MB` exception *(> 2 GB $\to$ user!)* |
| F3-S5 | `BridgeD6` | `CNFBridge_D6`, `CNFCore_D6`, `E2Bounds_D6` | `c6CutClausesD6_sound`, `profileUnitClausesD6_sound`, `b1ZeroClausesD6_sound`, `s11BridgeClausesD6_sound` (`[m2]`), `cnfD6_sat_of_sorted` | ~320 | `170–250 MB` | `1,880–2,000 MB` | Needs `≤ 2000 MB` both-agree exception |
| F3-S6 | `LeavesD6_Cov` | `LeavesD6_Data`, `BridgeD6`, `E2Bounds_D6` | Proves `leavesD6List_covered` via pure-`Init` `rfl` tables + `(e2)`/`(e2-r9)` profile bounds | ~160 | `160–220 MB` | `1,860–1,960 MB` | Needs `≤ 2000 MB` both-agree exception |
| F3-S7 | `HairyK5_D6` | `v2_B4.ReductionC6`, `SimpleGraph.Basic` | 15-vertex $H_{3,6}$ (`[m4]` analytical `fin_cases a` on 10 pendant vertices) | ~150 | `150–210 MB` | `1,850–1,940 MB` | Needs `≤ 2000 MB` both-agree exception |
| F3-S8 | `SoundnessC6_D6` | `LeavesD6_Cov`, `HairyK5_D6`, `SimpleGraph.{LineGraph,Metric}` | `c6free_strong_clique_bound_deg6_conditional`, `_mathlib`, `hairyK5_d6_sharpness`, `#print axioms` | ~130 | `150–210 MB` | `1,880–1,960 MB` | Needs `≤ 2000 MB` both-agree exception |
| *(F3 Audit)* | *Cold upstream rebuild (`v2_B4` + `d5_lemmas`)* | *Frozen audited files* | *Rebuilt only in Phase 4 cold `/tmp/D6AUDIT` verification* | *(frozen)* | `160–340 MB` | **`1,850–2,190 MB`** *(`OPathFreeD5`/`ProfileSortD5` `> 2 GB`!)* | **ABOVE `2 GB` $\to$ MUST GO BACK TO USER!** |

### 5.3 Mandatory `module` + `--setup` Pitfall Fixes A–C (`CRITIQUE_D6` §2.2 — Applied on Primary Path)

1. **Pitfall A — Opaque `public def` Without `@[expose]` (`Lean/Elab/DeclModifiers.lean:85-109`):**
   - *Hazard:* In `module` mode, `public def` hides its body from downstream modules, breaking `rfl`, `unfold`, `simp`, and `decide` on `cnfD6Gen`, `leavesD6List`, `eVar`, `S_set`, `profiles6`, `casesD6C6`, etc.
   - *Exact Fix (Required on every Primary `module` file A0–A3, M1–M18):* Wrap all transparent definitions and structures in **`@[expose] public section ... end`** (matching Mathlib's own convention in `SimpleGraph/LineGraph.lean:18`), keeping proof bodies private (`public theorem`).
2. **Pitfall B — `#eval` Fails in `module` Mode Without `meta import` (`Lean/Environment.lean:2150-2197, 2522-2539`):**
   - *Hazard:* Plain `import` inside a `module` file sets `needsIRTrans = false` (`irPhases = .runtime`), so `#eval emitShardD6 leavesD6_s<k>` fails unless every imported module is loaded via `meta import`.
   - *Exact Fix (Applied in Part A rows A4–A5):* Keep `EmitCore_D6` and all `EmitC6_D6_s01..sNN` as **plain non-`module` pure-`Init` files** (NO `module` header, NO `--setup` needed — `#eval` works natively out of the box!). Because they import ONLY `Init` + pure-`Init` `CNFCore_D6` + 1 single `CutsD6_s<k>`, their total `VmRSS` stays **`380–540 MB`** (`≤ 54%` of `1 GB`)! *(In Lean `v4.33.1`, a plain non-`module` file freely imports `module` `.olean` files; only the reverse direction is disallowed at `Environment.lean:2115-2119`.)*
3. **Pitfall C — 400-LOC Mathlib `VmRSS` Razor-Edge (`~860–1,010 MB`) & Weak 5-Line Gate 0A:**
   - *Hazard:* Mapped `.olean+.ir` (`558–645 MiB`, ~85–95% faulted = `~500–600 MiB`) + `libleanshared.so` (`~80–110 MiB`) + elaboration `RssAnon` (`~200–280 MiB` on a 400-LOC tactic proof) pushes a heavy tactic module (`Core.Budget`) right up to `1,000 MB`; a 5-line Gate 0A stub misses the `+60–120 MB` elaboration heap.
   - *Exact Fix:*
     1. Split `Core.Budget` into two `≤ 220`-LOC files (`Core.Budget_A` + `Core.Budget_B`) and keep `SoundnessC6_D6_Mathlib` free of `Ring`/`Zify`/`Linarith` (`563 MiB` mapped disk, NOT `670 MiB`), capping every primary Mathlib module at `≤ 360` LOC (`-j1 -M 1400 -s 65536 -DElab.async=false`).
     2. Run **mandatory Gate 0A** (§7.2) on a **realistic ~300-LOC proof module importing `SimpleGraph.{Basic,Finite,DegreeSum} + Sym2 + Finset.Card + Fintype.Card + Ring + Zify + Linarith`** (plus a second `LineGraph + Metric` probe), recording peak `VmRSS`, `RssAnon`, and `RssFile` from `/proc/<pid>/smaps_rollup`. If any individual `module`+`--setup` file still measures `1,000–1,070 MB` `VmRSS` after splitting to `≤ 200` LOC, planner + builder document that it truly cannot go lower and invoke the user's `≤ 2000 MB` exception for only that module.

### 5.4 Acyclic Module Dependency DAG (`[M1]` & `[m1]` Fixed)

```text
  [PRIMARY — module + --setup (TOTAL VmRSS ≤ 1 GB)]       [FALLBACK F3 ONLY — Legacy S1 (needs ≤ 2000 MB exc.)]
  CNFSemantics_D6 → CNFCore_D6 (defs + leafIdD6)          CNFCore_D6 (defs + leafIdD6 + ValidCNF)
    ├── CutsD6_s01..sNN (≤400 core cuts)                    ├── CutsD6_s01..sNN (≤400 core cuts)
    │     ├── LeavesD6_Data                                 │     ├── LeavesD6_Data
    │     └── EmitCore_D6 → EmitC6_D6_s01..sNN (plain!)     │     └── EmitCore_D6 → EmitC6_D6_s01..sNN (plain!)
    └── Core.Reduction → Core.Budget_A → Core.Budget_B      └── CNFBridge_D6 (+ v2_B4.{CNF,Soundness})
          ├── Core.SortedWitness (+ CNFCore_D6)
          ├── Core.OPathFree, Core.Swap01, BoundsD6       (frozen) BoundsD5, OPathFreeD5, Swap01D5, ProfileSortD5
          └── ProfileSortD6_Stage1 → ProfileSortD6_Stage3   ├── BoundsD6
                └── E2Helpers_D6 → E2Bounds_D6 → ReduceD6   ├── E2Helpers_D6 (on ProfileSortD5.ProfileSortedWitness!)
                      ├── BridgeD6_Clauses → BridgeD6_Main  └── E2Bounds_D6 (on BoundsD6 + E2Helpers_D6 + Swap01D5)
                      └── LeavesD6_Cov (+ LeavesD6_Data)          ├── BridgeD6 (+ CNFBridge_D6 + CNFCore_D6)
                            └── SoundnessC6_D6_Core               └── LeavesD6_Cov (+ LeavesD6_Data + BridgeD6)
                                  └── SoundnessC6_D6_Mathlib            └── SoundnessC6_D6 (+ HairyK5_D6 + LineGraph/Metric)
                                        (+ HairyK5_D6_Core)
```
*(Zero circular imports in either primary or fallback design; `leafIdD6` strictly upstream of `LeavesD6_Data` and `EmitCore_D6`.)*

---

## (6) Exact Gate 0B Pilot Job List (Ordered Smallest First) (`[M3]`)

All 18 pilot jobs below were pre-screened via PySAT `cadical195` (`/tmp/d6plan/pilot_results.json`, `/tmp/d6crit2/scan_392_results.json`, `/tmp/d6fix/analyze_plan_v2.py`; zero LRAT / zero `cake_lpr` executed during planning). All pilot files live strictly under `/tmp/D6PILOT/` (zero `.cnf`/`.lrat*` on `/workspace`).

**Tool paths (verified on box):**
- `RUN=/workspace/research/STRC6/d6sat/run_low_d6.sh` *(patched per [`RUNNER_REVIEW.md`](file:///workspace/research/STRC6/d6sat/RUNNER_REVIEW.md) `B1, M1–M4, m1–m4` in Gate 0R — NEVER run unpatched `run_low_d6_candidate.sh` or `run_low_d5.sh`!)*
- `CADICAL=/workspace/tools/sms/cadical_sms/build/cadical` *(strictly **no `-t`**, SIGSTOP-safe)*
- `DRAT=/workspace/tools/drat-trim/drat-trim`
- `CAKE=/workspace/tools/cake_lpr/cake_lpr_safe`
- `DIR=/tmp/D6PILOT` (`mkdir -p /tmp/D6PILOT/{cnf,drat,lrat,lrat_xz}`)

*(Runner `need_MB` rule: `need ≤ 300` runs under `tinycap.py` with hard RSS kill `> need` MB and `RLIMIT_AS = need + 200` MB; `need ≥ 301` runs under `memacct.py $((need+1500))` with `prlimit --as=4 GB`, allowing `cake_lpr_safe` to auto-size `--CML_HEAP_SIZE=2867 --CML_STACK_SIZE=614` cleanly. Any `rc = 75` is a retryable memory/lock yield.)*

### 6.1 Part A — 5 SAT Non-Vacuity Controls (Ordered Smallest First; Exercises `S11` Blocks 1–4, `T2m`, and `unsplit`)

Each control builds its static `C6`-free CNF (base CNF + CEGAR cuts found by `pilot_gen.py` on `/tmp/D6PILOT/cnf/<id>.cnf`), runs standalone `cadical` via `$RUN` (no LRAT/no `cake_lpr`), and runs brute-force `verify_witness` checking `cpairs` filtering, `maxDeg ≤ 6`, `|C| ≥ T`, strong adjacency, profile match, and full DFS `C6`-freeness:

| Order | Job ID | Leaf Spec (`D = 6`, `not2a`) | Vars / Base Cl / Cuts | Runner `need_MB` | Est. RSS | `/tmp` Disk (`.cnf`) | Exact Command via Runner | Expected Status |
|---:|---|---|---:|---:|---:|---:|---|---|
| **1** | `J01_CTRL_S11_k3` | `(12, 7)(3,1,1)` `T=15` `light`, `t2m=F` *(tests `S11` Blocks 1–4)* | `1,796 / 4,848 / 0` | `250` (`TINY`) | `~40 MB` | `~105 KB` | `$RUN 250 $CADICAL $DIR/cnf/J01_CTRL_S11_k3.cnf > $DIR/J01.out` | **`rc = 10` (`s SATISFIABLE`)**, `verify_witness=OK` (`\|E\|=15, \|C\|=15`) |
| **2** | `J02_CTRL_S11_k1` | `(12, 8)(1,4,1)` `T=15` `light`, `t2m=F` *(tests `S11` Block 1)* | `2,059 / 5,453 / 45` | `250` (`TINY`) | `~45 MB` | `~120 KB` | `$RUN 250 $CADICAL $DIR/cnf/J02_CTRL_S11_k1.cnf > $DIR/J02.out` | **`rc = 10` (`s SATISFIABLE`)**, `verify_witness=OK` (`\|E\|=19, \|C\|=15`) |
| **3** | `J03_CTRL_S11_k2` | `(12, 8)(2,2,2)` `T=15` `light`, `t2m=F` *(tests `S11` Blocks 1–3)* | `2,059 / 5,789 / 18` | `250` (`TINY`) | `~45 MB` | `~125 KB` | `$RUN 250 $CADICAL $DIR/cnf/J03_CTRL_S11_k2.cnf > $DIR/J03.out` | **`rc = 10` (`s SATISFIABLE`)**, `verify_witness=OK` (`\|E\|=19, \|C\|=16`) |
| **4** | `J04_P1_CTRL_k0` | `(15, 7)(0,5,0)` `T=20` `light`, `t2m=T` *(tests `T2m` + sharp `T=20`)* | `3,114 / 9,107 / 422` | `250` (`TINY`) | `~55 MB` | `~205 KB` | `$RUN 250 $CADICAL $DIR/cnf/J04_P1_CTRL_k0.cnf > $DIR/J04.out` | **`rc = 10` (`s SATISFIABLE`)**, `verify_witness=OK` (`\|E\|=21, \|C\|=20, prof=(0,5,0)`) |
| **5** | `J05_CTRL_unspl` | `(15, 7)` `T=20` `unsplit`, `t2m=F` *(tests `unsplit` + exact $H_{3,6}$)* | `2,936 / 9,364 / 2,612` | `300` (`TINY`) | `~65 MB` | `~270 KB` | `$RUN 300 $CADICAL $DIR/cnf/J05_CTRL_unspl.cnf > $DIR/J05.out` | **`rc = 10` (`s SATISFIABLE`)**, `verify_witness=OK` (`\|E\|=20, \|C\|=20`, $H_{3,6}$) |

### 6.2 Part B — 13 UNSAT LRAT + `cake_lpr_safe` Pilot Leaves (Ordered Strictly Smallest Est. `cake_lpr` RSS First)

For each leaf with `raw cuts > 0` (`J08`, `J09`, `J11`, `J13`, `J15`, `J16`, `J17`), Step 1 prunes cuts first via `cadical` DRAT + `drat-trim -c` to emit the static pruned CNF `$DIR/cnf/<ID>.cnf` (deleting `.drat`/`.core` immediately). Every leaf then runs LRAT generation + `cake_lpr_safe` verification + immediate `xz -1` & `rm -f` raw `.lrat`:

| Order | Job ID | Leaf Spec (`D=6, T=21`, `not2a`, `S11`) | Vars / Base Cl / Raw Cuts / PySAT Conf | `need_MB` (`DRAT` / `LRAT` / `cake`) | Est. RSS (`cadical` / `cake_lpr`) | Est. `/tmp` Disk (`.cnf` / raw `.lrat` / `.xz`) | Expected Status |
|---:|---|---|---:|---|---:|---:|---|
| **6** | `J06_P0_r12` | `(13, 12)(0,5,5)` `r12Light`, `t2m=F` *(smoke `r12Light`+`b1Zero`)* | `3,722 / 18,106 / 0 / 65` | `— / 250 / 300` | `~30 / 50–56 MB` | `371 KB / 0.15 MiB / 0.06 MiB` | `cadical rc=20` (`s UNSATISFIABLE`), **`cake rc=0` (`s VERIFIED UNSAT`)** |
| **7** | `J07_P10` | `(14, 9)(0,4,3)` `light`, `t2m=T` *(hardest `r0=9`)* | `3,491 / 10,960 / 0 / 8,374` | `— / 300 / 600` | `~50 / 110–154 MB` | `225 KB / 1.3–2.1 MiB / 0.9 MiB` | `cadical rc=20`, **`cake rc=0` (`s VERIFIED UNSAT`)** |
| **8** | `J08_P2` | `(15, 6)` `unsplit`, `t2m=F` *(peak `r0=6` cuts)* | `2,829 / 7,807 / 950 / 9,953` | `400 / 400 / 600` | `~55 / 119–170 MB` | `186 KB / 1.6–2.5 MiB / 1.0 MiB` | `drat s VERIFIED`, `cadical rc=20`, **`cake rc=0` (`s VERIFIED UNSAT`)** |
| **9** | `J09_P4` | `(18, 7)(0,5,0)` `light`, `t2m=T` *(mid-high `r0=7`)* | `4,412 / 14,366 / 600 / 10,491` | `400 / 400 / 600` | `~65 / 137–191 MB` | `311 KB / 1.7–2.6 MiB / 1.1 MiB` | `drat s VERIFIED`, `cadical rc=20`, **`cake rc=0` (`s VERIFIED UNSAT`)** |
| **10** | `J10_P9_corr` | `(30, 8)(0,5,1)` `light`, **`t2m=F`** *(`[M3]` fixed!)* | `12,265 / 41,111 / 0 / 678` | `— / 400 / 800` | `~85 / 139–208 MB` | `843 KB / 0.8–2.0 MiB / 0.8 MiB` | `cadical rc=20`, **`cake rc=0` (`s VERIFIED UNSAT`)** |
| **11** | `J11_P3b_maxcut` | `(14, 7)(0,5,0)` `light`, `t2m=T` *(`[M3]` #1 raw cuts!)* | `2,820 / 7,818 / 1,090 / 13,771` | `400 / 400 / 800` | `~65 / 154–225 MB` | `190 KB / 2.2–3.4 MiB / 1.4 MiB` | `drat s VERIFIED`, `cadical rc=20`, **`cake rc=0` (`s VERIFIED UNSAT`)** |
| **12** | `J12_P9b_maxcl` | `(30, 8)(4,1,1)` `light`, **`t2m=F`** *(#1 clauses, `S11` UNSAT)* | `12,265 / 52,081 / 0 / 80` | `— / 500 / 800` | `~95 / 160–230 MB` | `1,068 KB / 0.8–2.0 MiB / 0.8 MiB` | `cadical rc=20`, **`cake rc=0` (`s VERIFIED UNSAT`)** |
| **13** | `J13_P3` | `(16, 7)(0,5,0)` `light`, `t2m=T` *(peak `r0=7` conf)* | `3,580 / 10,832 / 800 / 13,780` | `400 / 500 / 800` | `~70 / 160–231 MB` | `244 KB / 2.2–3.4 MiB / 1.4 MiB` | `drat s VERIFIED`, `cadical rc=20`, **`cake rc=0` (`s VERIFIED UNSAT`)** |
| **14** | `J14_P5` | `(20, 7)(0,5,0)` `light`, `t2m=T` *(high-`n` `r0=7` `0`-cut)* | `5,316 / 18,420 / 0 / 12,789` | `— / 500 / 800` | `~75 / 166–232 MB` | `378 KB / 2.1–3.2 MiB / 1.3 MiB` | `cadical rc=20`, **`cake rc=0` (`s VERIFIED UNSAT`)** |
| **15** | `J15_P7` | `(18, 8)(0,5,1)` `light`, `t2m=T` *(mid `r0=8` cuts)* | `4,981 / 17,711 / 550 / 14,575` | `400 / 500 / 1000` | `~80 / 181–256 MB` | `378 KB / 2.3–3.6 MiB / 1.5 MiB` | `drat s VERIFIED`, `cadical rc=20`, **`cake rc=0` (`s VERIFIED UNSAT`)** |
| **16** | `J16_P6` | `(16, 8)(0,5,1)` `light`, `t2m=T` *(#2 global conf)* | `4,047 / 13,223 / 650 / 15,840` | `400 / 500 / 1000` | `~80 / 184–266 MB` | `289 KB / 2.5–4.0 MiB / 1.6 MiB` | `drat s VERIFIED`, `cadical rc=20`, **`cake rc=0` (`s VERIFIED UNSAT`)** |
| **17** | `J17_P6b_peak` | `(15, 8)(0,5,1)` `light`, `t2m=T` *(#1 global conf!)* | `3,610 / 11,246 / 550 / 16,585` | `400 / 600 / 1200` | `~85 / 187–273 MB` | `246 KB / 2.7–4.2 MiB / 1.7 MiB` | `drat s VERIFIED`, `cadical rc=20`, **`cake rc=0` (`s VERIFIED UNSAT`)** |
| **18** | `J18_P8` | `(19, 8)(0,5,1)` `light`, `t2m=T` *(#1 `0`-cut leaf!)* | `5,478 / 20,222 / 0 / 15,681` | `— / 600 / 1200` | `~90 / 196–277 MB` | `415 KB / 2.5–3.9 MiB / 1.6 MiB` | `cadical rc=20`, **`cake rc=0` (`s VERIFIED UNSAT`)** |

**Exact Sequential Runner Commands for Each UNSAT Pilot Job `<ID>` (executed in exact order `J06 → J18`, with `<N_DRAT>`, `<N_LRAT>`, `<N_CAKE>` from the table above):**

```bash
# (A) Only for cut leaves (J08, J09, J11, J13, J15, J16, J17): prune raw CEGAR cuts via drat-trim
$RUN <N_DRAT> $CADICAL -q --binary=true $DIR/cnf/<ID>_raw.cnf $DIR/drat/<ID>.drat    # expect rc=20
$RUN <N_DRAT> $DRAT $DIR/cnf/<ID>_raw.cnf $DIR/drat/<ID>.drat -c $DIR/drat/<ID>.core # expect rc=0, "s VERIFIED"
# (Python extracts core cuts into static pruned $DIR/cnf/<ID>.cnf, then deletes _raw.cnf/.drat/.core)
rm -f $DIR/cnf/<ID>_raw.cnf $DIR/drat/<ID>.drat $DIR/drat/<ID>.core

# (B) All 13 UNSAT pilot leaves (J06..J18): generate binary LRAT (NO -t!), check via cake_lpr_safe, compress, delete raw
$RUN <N_LRAT> $CADICAL -q --lrat=true --binary=true $DIR/cnf/<ID>.cnf $DIR/lrat/<ID>.lrat
# Expected: rc=20 and stdout contains "s UNSATISFIABLE"

$RUN <N_CAKE> $CAKE $DIR/cnf/<ID>.cnf $DIR/lrat/<ID>.lrat > $DIR/lrat/<ID>.cake.out
# Expected: rc=0 AND tail -n1 $DIR/lrat/<ID>.cake.out == "s VERIFIED UNSAT"

xz -1 -c $DIR/lrat/<ID>.lrat > $DIR/lrat_xz/<ID>.lrat.xz && rm -f $DIR/lrat/<ID>.lrat
```
*(Total Gate 0B `/tmp/D6PILOT` footprint: `~5.3 MiB` `.cnf` + `≤ 5 MiB` transient single `.lrat` + `~14–22 MiB` persistent `.lrat.xz` = **`< 30 MiB` peak `/tmp` disk**, **`0` bytes** on `/workspace` except the tiny JSON summary report.)*

---

## (7) Risks, Pre-Execution Gates (0R, 0A, 0B), and Explicit Fallbacks

### 7.1 Concrete Risk Register & Mitigations

| # | Risk | Likelihood | Severity | Quantitative Trigger | Exact Fallback / Mitigation |
|---|---|---:|---:|---|---|
| **R1** | **Unprobed or standalone-`cadical` leaf exceeds `800 MB` `cake_lpr` RSS** (despite all 392/392 PySAT leaves `≤ 16.6k` conf) | Low (`10%`) | High | Gate 0B OR Phase 2 sees ANY leaf `> 700 MB` `cake_lpr` RSS or `> 12 MiB` raw LRAT | **Fallback F1 (Selective Depth-2/3 `CubeTree` C&C):** Add `~150` LOC `CubeTree.covers` branching on 2–3 high-degree `e(s, o)` variables strictly on offending leaf(s), splitting into `4–8` sub-leaves each `< 400 MB` `cake_lpr` RSS. |
| **R2** | **Large-`n` `r0 = 8` tail (`n = 25..30`, `52k` cl) exceeds `700 MB` `cake_lpr` RSS** | Low (`5–10%`) | Medium | Gate 0B jobs `J10_P9_corr` or `J12_P9b_maxcl` exceed `700 MB` `cake_lpr` RSS | **Fallback F2 (Stage 4 `n' ≤ 24` Cap):** Enable verified `CCKP43` + Tutte–Berge + Step 5 `n' ≤ 24` bound (`+~350` Lean LOC), removing all `56` leaves at `n = 25..30` and capping max CNF at `8,263 vars / 35,447 cl`. |
| **R3** | **Primary `module`+`--setup` Pitfall C `TOTAL VmRSS` overshoot (`> 1,000 MB`) or toolchain edge case** | Medium (`20%`) | Medium | Mandatory Gate 0A realistic ~300-LOC `DegreeSum+Zify+Linarith` probe fails or exceeds `1,000 MB` `VmRSS` | First split offending module to `≤ 200` LOC (`-M 1400`) and remove unneeded tactics. If a single `module`+`--setup` file still sits at `1,000–1,070 MB`, planner + builder invoke the `≤ 2000 MB` both-agree exception for that module. **Fallback F3 (Legacy Design S1)** is used ONLY if `module`+`--setup` hits an unresolvable toolchain blocker, requiring the `≤ 2000 MB` both-agree exception on every legacy Mathlib module (`1,840–2,000 MB`) and **going back to the user** for any module `> 2,000 MB` (e.g., cold upstream rebuild of `OPathFreeD5`/`ProfileSortD5` at `2,176–2,190 MB`). |
| **R4** | **Host `virtio_balloon` re-inflation (`MemAvailable ~2.7 GB`) or `W = 29` resumes mid-batch** | Medium (`25%`) | Medium | `rc = 75` (`GATE_TIMEOUT`/`LOCK_TIMEOUT`/`LEAN_W29_YIELD`/`LEAN_LOWAVAIL_KILL`) | **Automatic Yield + Atomic Resume:** Both patched `run_low_d6.sh` (`MAXWAIT` $\to$ `rc = 75`, lock released during sleep) and `run_low_lean_candidate_v3.sh` (`rc = 75`) yield cleanly; `cadical` has no `-t` (SIGSTOP-safe); per-leaf atomic JSON checkpoints resume with zero lost work. |
| **R5** | **Single leaf exceeds `400` `drat-trim` core cuts (`[M2]`)** | High (`~4` leaves expected) | Low | Any leaf has `> 400` core cuts after `drat-trim` | **Automatic Sub-Leaf Chunking:** Phase 1C auto-splits any `> 400`-cut leaf across `CutsD6_s<k>a`/`b` (`≤ 400` tuples each) concatenated via `++`, keeping every `CutsD6_*` `.olean ≤ 1.4 MiB` and `RssAnon ≤ 160 MB`. |
| **R6** | **Lean-vs-Python DIMACS drift** (subtle ordering bug in `S11` `[m2]` or `T2m`) | Low (`10%`) | High (caught early) | Any SHA-256 mismatch in Phase 1D parity check | **Zero-drift gate:** Phase 1D requires `392/392` exact SHA-256 byte-identity + `audit_dimacs_file` + shard-symbol check BEFORE Phase 2 starts. |
| **R7** | **Unexpected `SAT` on a `T = 21` leaf** | Very Low (`< 1%`) | Critical | Any `T = 21` leaf returns `SAT` with `0` $C_6$ cycles | **Immediate `SAT_STOP`:** Halt batch, dump witness to `/tmp/D6SAT/SAT_STOP.json` + `STRC6/d6sat/SAT_STOP.md`, run brute-force `verify_witness`, and investigate before any further run. |

### 7.2 Mandatory Pre-Commit Go/No-Go Gates (Next Execution Session, `< 5 min` Total)

1. **Gate 0R — Runner Patch & Smoke Test (`[B1]`):** Apply the exact patch in [`STRC6/d6sat/RUNNER_REVIEW.md`](file:///workspace/research/STRC6/d6sat/RUNNER_REVIEW.md) §4 (`B1, M1–M4, m1–m4`) to create `STRC6/d6sat/run_low_d6.sh` (`chmod 0755`) and pass all 5 isolated `/tmp` smoke tests (`bash -n`, invalid `need`/`MAXWAIT=abc`/`MAXWAIT=1.5`/no-cmd `rc=2`, `MAXWAIT=0` on held lock $\to$ `LOCK_TIMEOUT rc=75` with `$C`, `SIGTERM` during heavy child + grandchild $\to$ immediate lock release & zero survivors, `SIGINT` on `TINY=1`). **Mandatory before running Gate 0B.**
2. **Gate 0A (MANDATORY) — Realistic ~300-LOC Lean `module` + `--setup` Calibration:** Because the user locked the `≤ 1 GB` cap to **TOTAL `VmRSS`**, compile a **realistic ~300-LOC proof module** importing `SimpleGraph.{Basic,Finite,DegreeSum} + Sym2 + Finset.Card + Fintype.Card + Ring + Zify + Linarith` (with `@[expose] public section` and `--setup=/tmp/D6PILOT/setup.json` omitting `.olean.private`/`.olean.server`) AND a second thin `LineGraph + Metric` probe (without `Ring`/`Zify`/`Linarith`) via `run_low_lean_candidate_v3.sh 600`, logging peak `VmRSS`, `RssAnon`, and `RssFile` from `/proc/<pid>/smaps_rollup`.
   - **PASS (`TOTAL VmRSS ≤ 1,000 MB`):** Execute the Primary `module`+`--setup` design (§5.2 Part B1).
   - **MARGINAL (`1,000–1,070 MB` after `≤ 200`-LOC split):** Planner + builder formally record the `≤ 2000 MB` both-agree exception on the offending module(s) only.
   - **HARD BLOCKER (`module`+`--setup` unusable):** Escalate to Fallback F3 (Legacy Design S1, §5.2 Part B2) under the `≤ 2000 MB` both-agree exception — and **go back to the user** before building any module exceeding `2,000 MB` `TOTAL VmRSS`.
3. **Gate 0B — 18-Job Ordered LRAT + `cake_lpr_safe` Pilot (`/tmp/D6PILOT/`, `< 3 min`, strictly smallest first via patched `run_low_d6.sh`):** Execute `J01..J05` (5 SAT controls) followed by `J06..J18` (13 UNSAT LRAT + `cake_lpr_safe` leaves) strictly sequentially per §6.
   - **GO:** All 5 SAT controls return `rc = 10` (`s SATISFIABLE`) with `verify_witness = OK` (`S11` Blocks 1–4, `T2m`, and `unsplit` all exercised), AND all 13 UNSAT leaves return `cadical rc = 20` + `cake_lpr_safe rc = 0` & `"s VERIFIED UNSAT"` with `cake_lpr` RSS `≤ 700 MB` (hard limit `800 MB`) and raw LRAT `≤ 12 MiB`.
   - **TRIGGER F1/F2:** If 1–3 mid-band leaves breach `700 MB`, enable Fallback F1 (`CubeTree` C&C); if `J10`/`J12` (`n = 30`) breaches `700 MB`, enable Fallback F2 (Stage 4 `n' ≤ 24` cap).

Status: READY
