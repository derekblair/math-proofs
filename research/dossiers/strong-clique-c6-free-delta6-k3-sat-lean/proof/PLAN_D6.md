# Execution Plan (`STRC6/d6sat/PLAN_D6.md`): Closing $\Delta = 6$ for $k = 3$ ($\omega'_2(G) \le 20$ for $C_6$-Free Graphs with $\Delta(G) \le 6$)

- **Date:** 2026-11-30 (PST)
- **Target Theorem:** Every finite simple $C_6$-free graph $G$ with $\Delta(G) \le 6$ satisfies $\omega'_2(G) \le 5(\Delta - 2) = 20$ (refuting $T = 21$), sharp via the 15-vertex hairy $K_5$ graph $H_{3,6}$ ($|V| = 15$, $|E| = |C| = 20$, $2$ pendant leaves per $K_5$ core vertex).
- **Context in $k = 3$ ($\Delta \ge 4$):**
  - $\Delta \ge 7$: Purely Lean-verified (`STRC6/ld7/`, PR #214; plus `ld8/` PR #210, `ld10/`, `ld3/`, `cckp43/`).
  - $\Delta = 5$: SAT + Lean certified (`max = 15`, PR #152; [`d5_lemmas/`](file:///workspace/research/STRC6/d5_lemmas/) + [`d5_batch/`](file:///workspace/research/STRC6/d5_batch/), [`AUDIT.md`](file:///workspace/research/STRC6/d5_batch/AUDIT.md) verdict `PASS-WITH-CONDITIONS`).
  - $\Delta = 4$: Disproved (`11 > 10` via $F_3$ / $G_3$, PR #185).
  - **$\Delta = 6$ is the final remaining case of $k = 3$ ($\Delta \ge 4$).**
- **Selected Architecture (Summary):** **Stage 3b+ Enhanced `ReducedWitness` SAT + Lean pipeline (`73` cells / `392` leaves)** — upgrading `ROUTES.md`'s `359`-leaf Stage 3b by also profile-splitting `r0 = 7` at `n = 12, 13, 21` to eliminate a `58,778`-conflict unsplit hotspot discovered by our PySAT scan (§2.1, §6) — with `(e1) + (e2) + (e2-r9)`, `not2a`, selective `T2m`, and clean disjoint `S11` binary clauses. Strictly smaller, cleaner, and lower-risk than a Tutte–Berge hybrid (proved quantitatively in §2.3), with Lean modules redesigned down to `≤ ~940 MB` total `VmRSS` (`≤ 260 MB` `RssAnon`) via pure-`Init` `CNFCore`/`Cuts`/`Emit` sharding + Lean `v4.33.1` `module`/`--setup` isolation (§5), and all `cake_lpr` jobs projected `≤ 500 MB` (`≤ 800 MB` hard cap, §4 & §6).
- **Hard Operational Constraints Respected:**
  - `W = 29` stays untouched and paused; `/workspace` disk reserve (`~20 GiB` free) is **never** used for `.cnf`, `.drat`, `.core`, `.lrat`, `.lrat.xz`, or `.olean` files (only `.lean` sources, small Python drivers, and SHA-256 JSON/text manifests `< 25 MB` live on `/workspace/research/STRC6/d6sat/`).
  - **All** LRAT proofs, CNFs, and `.olean` build outputs live strictly under `/tmp` (`117 GiB` free), compressed with `xz -1` immediately after `cake_lpr_safe` verification with raw `.lrat` deleted immediately, backed by SHA-256 manifests persisted in `STRC6/d6sat/manifests/`.
  - Every heavy job (CEGAR/`drat-trim`, LRAT emission, `cake_lpr_safe`, Lean compile/emit) runs strictly sequentially, one at a time, through the approved memory gate (`run_low_d5.sh` for SAT/`drat-trim`/`cake_lpr_safe`, `run_low_lean_candidate_v3.sh` for Lean).

---

## (1) End-to-End Certification Chain and Trusted Computing Base (Exact PR #152 Pattern)

We replicate the audited, tamper-tested certification architecture of PR #152 ([`d5_batch/AUDIT.md`](file:///workspace/research/STRC6/d5_batch/AUDIT.md), [`d5_batch/BATCH_REPORT.md`](file:///workspace/research/STRC6/d5_batch/BATCH_REPORT.md), [`d5_batch/SoundnessC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/SoundnessC6_D5.lean), [`d5_batch/EmitC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/EmitC6_D5.lean), [`d5_batch/BridgeD5.lean`](file:///workspace/research/STRC6/d5_batch/BridgeD5.lean), [`d5_batch/LeavesD5.lean`](file:///workspace/research/STRC6/d5_batch/LeavesD5.lean)) adapted to $\Delta = 6, T = 21$ and sharded for low Lean RSS.

### 1.1 Logical Flow: From Arbitrary Graph to External UNSAT Certificates

```text
  Arbitrary finite simple C6-free G on Fin N, G.maxDegree <= 6, strong clique C (|C| >= 21)
        │
        │  [PROVED IN LEAN: strong_clique_reduction6_c6 + lemma4_bounds_6_21]
        ▼
  ReducedWitnessC6 6 21  (n', r0) ∈ casesD6 (151 general cells), C6Free G'
        │
        │  [PROVED IN LEAN: (e1) OPathFree + (e2) r0∈{10,11,12} + (e2-r9) r0=9]
        │  [+ (a1) orientAnchorDeg (swap01) + SB1/SB2 sort_stage1_inv / sort_stage3_inv]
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
    (including soundness of EVERY profile unit, min-degree counter, b1Zero,
     S11 binary bridge clause, upfront T1/T2b/sel-T2m C6 cut, and residual CEGAR cut)
        │
        │  [PROVED IN LEAN: cnfD6List_valid (1 ≤ |l| ≤ cnfD6NumVars p)]
        │  [EXECUTED BY LEAN #eval: sharded EmitC6_D6_<shard>.lean → /tmp/D6SAT/cnf_lean/<leaf>.cnf]
        │  [CROSS-CHECKED: 392/392 SHA-256 byte-identical vs Python d6_serializer.py + DIMACS audit]
        ▼
  392 authoritative DIMACS .cnf files on /tmp/D6SAT/cnf_lean/
        │
        │  [UNTRUSTED SOLVER: cadical -q --lrat=true --binary=true (NO -t) → .lrat]
        │  [TRUSTED EXTERNAL CHECKER: cake_lpr_safe <leaf>.cnf <leaf>.lrat → "s VERIFIED UNSAT" (rc=0)]
        │  [ARCHIVE: xz -1 → /tmp/D6SAT/lrat_xz/<leaf>.lrat.xz; rm raw .lrat; SHA-256 manifests]
        ▼
  Discharges external hypothesis hUNSAT : ∀ p ∈ leavesD6List, ∀ σ, evalCNF σ (cnfD6 p) = false
        │
        │  [PROVED IN LEAN: c6free_strong_clique_bound_deg6_conditional / _mathlib]
        ▼
  C.card ≤ 20   (sharpness |C| = 20 proved UNCONDITIONALLY in Lean via HairyK5_D6.lean)
```

### 1.2 Exact Boundary: What IS Proved in Lean vs. What Is Checked Externally

Following [`d5_batch/AUDIT.md`](file:///workspace/research/STRC6/d5_batch/AUDIT.md#L27-L50) verbatim, we keep the Lean/external boundary explicit and zero-ambiguity:

#### A. Proved Unconditionally Inside the Lean `v4.33.1` Kernel (Axioms `⊆ {propext, Classical.choice, Quot.sound}`)
Zero `sorry`, zero `admit`, zero `native_decide`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero custom `axiom`/`opaque`/`unsafe`/`partial`:
1. **Witness Reduction, Pruning, Orientation & Sorting (`c6free_d6_reduce_and_sort_unordered`):**
   - Given any `{N : ℕ}`, `G : SimpleGraph (Fin N)`, `MaxDegreeLe G 6`, `IsStrongClique G C 21`, `C6Free G`, constructs `sw : ProfileSortedWitness 6 21` satisfying `(sw.n', sw.r₀) ∈ casesD6C6` (73 cells), `(sw.k11, sw.k10, sw.k01) ∈ profiles6 sw.r₀` ($k_{10} \ge k_{01}$ via `swap01` on plain `ReducedWitness`, avoiding any `ReducedWitness6.hseed_orient` conflict), the exact per-profile `(e2)` and `(e2-r9)` bounds (`r0 = 9` caps `5, 4, 3, 2, 1, 0`; `r0 = 10` `(2,3,3) → |O| = 0`), and `C6Free sw.G'`.
2. **Leaf Coverage & Encoding Soundness (`leavesD6List_covered`, `cnfD6_sat_of_sorted`, `c6free_6_21_implies_cases_sat`):**
   - Proves that every such `sw` matches a compatible leaf `p ∈ leavesD6List` (`leavesD6List.length = 392`), and that `∃ σ : ℕ → Bool, evalCNF σ (cnfD6 p) = true`.
   - **Every single clause family is proved sound inside Lean** (none assumed): `cnfGen` (`coreClauses`, `atMostSeq`, `atLeastSeq`, `lexGeEnc` SB2), `profileUnitClausesD6`, min-degree `atLeastSeq` (`dMin = max 1 (r0 - 6)`), `b1ZeroClausesD6` (at `r0 = 12`), clean disjoint `s11BridgeClausesD6` (binary clauses for `k11 ≥ 1`), upfront generative `T1`/`T2b`/selective-`T2m` $C_6$ blocking clauses, and all `drat-trim`-pruned residual `extraCuts` (filtered via `validC6Tuple p.n` so malformed tuples are impossible).
3. **DIMACS Literal Validity (`cnfD6List_valid`):**
   - Proves `∀ p ∈ leavesD6List, ValidCNF (cnfD6NumVars p + 1) (cnfD6 p)`, guaranteeing `1 ≤ l.natAbs ≤ cnfD6NumVars p` (zero `0`-literals, zero out-of-range variables) for all 392 leaves.
4. **Conditional Upper Bound (`c6free_strong_clique_bound_deg6_conditional` & `c6free_strong_clique_bound_deg6_mathlib`):**
   - Proves the exact implication `hUNSAT → C.card ≤ 20`, where `hUNSAT := ∀ p ∈ leavesD6List, ∀ σ : ℕ → Bool, evalCNF σ (cnfD6 p) = false`.
   - `c6free_strong_clique_bound_deg6_mathlib` uses pure Mathlib definitions directly (`G.maxDegree ≤ 6`, `¬ ∃ u (p : G.Walk u u), p.IsCycle ∧ p.length = 6`, `G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2`, `C.card ≤ 20`), with zero custom graph redefinitions.
5. **Unconditional Sharpness Lower Bound (`hairyK5_d6_sharpness` in `HairyK5_D6.lean`):**
   - Proves unconditionally (zero SAT dependency) that the 15-vertex hairy $K_5$ graph $H_{3,6}$ (`Fin 15`, core $K_5 = \{0, 2, 3, 4, 5\}$ plus 2 pendant leaves per core vertex) has `maxDegree ≤ 6`, no Mathlib `Walk.IsCycle` of length 6, and a Mathlib strong clique of cardinality `20`.

#### B. Discharged Externally (How Lean Connects to `cake_lpr`)
Unsatisfiability of the 392 CNFs (`hUNSAT`) is **not** checked inside the Lean kernel (checking tens of megabytes of LRAT inside Lean's WHNF kernel is infeasible, and `native_decide` is banned). Instead, `hUNSAT` is discharged by the exact PR #152 chain:
1. **Authoritative Lean DIMACS Emission (`EmitC6_D6_<shard>.lean`):**
   - Each sharded emitter calls `cnfD6Gen p 6 21` directly (definitionally identical to `cnfD6 p` and `cnfD6NumVars p`, **not** a separate re-implementation) and streams `p cnf {nv} {cls.length}` followed by `String.intercalate " " (c.map toString) ++ " 0"` to `/tmp/D6SAT/cnf_lean/<leaf_id>.cnf`.
   - Definitional equality (`rfl`) between the concatenation of all shard leaf lists emitted by `EmitC6_D6_*` and `LeavesD6.leavesD6List` is verified in Lean, and pairwise distinctness of all 392 `leafIdD6` filenames prevents silent overwrites.
   - All 392 Lean-emitted `.cnf` files are checked for **100% SHA-256 byte-identity** against independent Python serializer `d6_serializer.py` and pass `audit_dimacs_file` (`0` empty clauses, exact header counts, `1 ≤ |l| ≤ nv`).
2. **Untrusted Proof Generation (`CaDiCaL`):**
   - `cadical -q --lrat=true --binary=true` (strictly **no `-t`** wall-clock timeout, SIGSTOP-safe) solves each authoritative Lean `.cnf` and emits a binary LRAT proof `/tmp/D6SAT/lrat/<leaf_id>.lrat`. CaDiCaL is completely outside the TCB.
3. **Trusted Proof Checking (`cake_lpr_safe`):**
   - HOL4/CakeML-verified `/workspace/tools/cake_lpr/cake_lpr_safe` (wrapping `cake_lpr.bin`, hashes checked against `/workspace/tools/cake_lpr/cake_lpr.sha256` `4/4 OK`) checks each `(cnf_lean/<leaf>.cnf, lrat/<leaf>.lrat)` pair.
   - Because `cake_lpr` exits `0` even on rejected proofs (verified in [`AUDIT.md`](file:///workspace/research/STRC6/d5_batch/AUDIT.md#L207-L218) `T1a–T1c`), acceptance strictly requires **`rc == 0` AND `stdout.strip().endswith("s VERIFIED UNSAT")`**.
   - Immediately upon verification, `.lrat` is compressed via `xz -1` to `/tmp/D6SAT/lrat_xz/<leaf_id>.lrat.xz`, raw `.lrat` is deleted, and SHA-256 hashes of both `.cnf` and `.lrat.xz` are recorded in `STRC6/d6sat/manifests/`.
4. **Independent Re-Encode & Fresh Audit Corroboration (Outside Formal TCB):**
   - As in PR #152 Phase 3 (`d5_batch/run_p3.py`) and [`AUDIT.md`](file:///workspace/research/STRC6/d5_batch/AUDIT.md#L161-L219), we run a completely independent Totalizer + suffix-SB2 Python encoder (`reenc/encoder_d6.py`) with CaDiCaL + `cake_lpr_safe` across all 392 leaves (plus 3 `k10 < k01` mirror spot-checks and 3 brute-force-verified SAT non-vacuity controls including `(15, 7)(0, 5, 0) T = 20` and `(15, 7) T = 20` unsplit), followed by an independent fresh audit session with zero-`.olean`-reuse rebuild, re-emission byte-identity check, full 392/392 LRAT replay, and a 10-case adversarial tamper suite.

### 1.3 Complete Trusted Computing Base (TCB)
Any claim of the unconditional mathematical theorem $\omega'_2(G) \le 20$ for $C_6$-free graphs with $\Delta(G) \le 6$ rests strictly on:
1. **Lean `v4.33.1` kernel** + standard axioms `{propext, Classical.choice, Quot.sound}` across all compiled `D6SAT` Lean modules (zero `sorry`/`native_decide`/custom axioms).
2. **Lean `#eval` DIMACS serializer** (`EmitCore_D6.lean`: `writeDIMACSStream` / `clauseToLineD6`), backed by `cnfD6List_valid` and audited 392/392 byte-identical on fresh rebuild with `0` empty clauses.
3. **HOL4/CakeML-verified `cake_lpr` binary** (`cake_lpr.bin` via `cake_lpr_safe`, verified against `cake_lpr.sha256`), certifying all 392/392 binary LRAT proofs as `s VERIFIED UNSAT`.
4. *(Not in TCB, defense-in-depth):* CaDiCaL, `drat-trim`, Python `d6_serializer.py`, and the independent Totalizer re-encode (`reenc_d6`) — bugs in any of these can never produce a false theorem, only a failed check or parity mismatch.

---

## (2) Cell/Leaf Decomposition, Completeness Argument, and Hybrid vs. Full `ReducedWitness` Decision

### 2.1 Pruning Progression & Exact 73-Cell / 392-Leaf Decomposition (`Stage 3b+`)

All counts below were independently recomputed and asserted in `/tmp/d6plan/verify_math.py` against [`d6/est.py`](file:///workspace/research/STRC6/d6/est.py) and `lemma4_bounds` arithmetic (`hT_tight`, `hT_bound`, `hhandshaking`, `lemma3_master_budget`, `lemma4_b_all_eq`, `lemma4_O_bound`, with $\Delta = 6$ even so no `r0 = 12` parity cut):

1. **Unordered Anchor Profiles `profiles6(r0)` ($k_{11} + k_{10} + k_{01} = r_0 - 2$, $k_{11} + k_{10} \le 5$, $k_{11} + k_{01} \le 5$, $k_{10} \ge k_{01}$):**
   - `r0 = 6` (`9` profiles): `(0,2,2), (0,3,1), (0,4,0), (1,2,1), (1,3,0), (2,1,1), (2,2,0), (3,1,0), (4,0,0)`
   - `r0 = 7` (`12` profiles): `(0,3,2), (0,4,1), (0,5,0), (1,2,2), (1,3,1), (1,4,0), (2,2,1), (2,3,0), (3,1,1), (3,2,0), (4,1,0), (5,0,0)`
   - `r0 = 8` (`9` profiles): `(0,3,3), (0,4,2), (0,5,1), (1,3,2), (1,4,1), (2,2,2), (2,3,1), (3,2,1), (4,1,1)`
   - `r0 = 9` (`6` profiles): `(0,4,3), (0,5,2), (1,3,3), (1,4,2), (2,3,2), (3,2,2)`
   - `r0 = 10` (`4` profiles): `(0,4,4), (0,5,3), (1,4,3), (2,3,3)`
   - `r0 = 11` (`2` profiles): `(0,5,4), (1,4,4)`
   - `r0 = 12` (`1` profile): `(0,5,5)`

2. **Pruning Progression (`151 → 73` cells; all verified in `/tmp/d6plan/verify_math.py`):**

| Stage | Pruning Applied | Cells | Leaves | `n` Range per `r0` (`6, 7, 8, 9, 10, 11, 12`) | Max Vars / Clauses |
|---|---|---:|---:|---|---|
| **Stage 0 (Raw)** | `lemma4_bounds_6_21` only | 151 | 542 | `7..22, 7..26, 8..30, 9..31, 10..32, 11..33, 12..34` | `21,635 / 122,560` |
| **Stage 1 (`+(e1)`)** | Generic `no_P3_in_O_of_c6Free` (`r0 ≥ 9`) | 112 | 440 | `7..22, 7..26, 8..30, 9..26, 10..23, 11..22, 12..20` | `12,265 / 52,081` |
| **Stage 2 (`+(e2)`)** | `|O| ≤ 2` (`r0=10,11`; `(2,3,3)→0`), `|O| ≤ 1` (`r0=12`) | 85 | 369 | `7..22, 7..26, 8..30, 9..26, 10..12, 11..13, 12..13` | `12,265 / 52,081` |
| **Stage 3 (`+(e2-r9)`)** | Exact per-profile `r0=9` caps `(5,4,3,2,1,0)` | 73 | 282 | `7..22, 7..26, 8..30, 9..14, 10..12, 11..13, 12..13` | `12,265 / 52,081` |
| **Stage 3b (`ROUTES.md`)** | `+ r0=7` split `n = 14..20` *(leaves `(12,7),(13,7),(21,7)` unsplit!)* | 73 | 359 | Same 73 cells *(hidden hotspot `(13,7)` unsplit: `58,778` conf!)* | `12,265 / 52,081` |
| **Stage 3b+ (SELECTED)** | **`+ r0=7` split `n = 12..21` + selective `T2m`** | **73** | **392** | **Same 73 cells; EVERY tested leaf `≤ 16,585` conflicts!** | **`12,265 / 52,081`** |
| **Stage 4 (Optional cap)** | `+ n' ≤ 24` via `CCKP43` + Tutte–Berge + Step 5 (`r0=7` split `12..21`) | 65 | 336 | Caps `r0=7,8` at `n ≤ 24` (`-8` cells / `-56` trivial `0`-cut leaves) | `8,263 / 35,447` |

**Why we upgrade Stage 3b (`359` leaves) to Stage 3b+ (`392` leaves, `+33` tiny leaves):**
Our PySAT hotspot scan (`/tmp/d6plan/check_r6_r7_hotspots.py`) uncovered a hidden bottleneck missed in [`d67/ROUTES.md`](file:///workspace/research/STRC6/d67/ROUTES.md): leaving `r0 = 7` unsplit at `n = 12, 13, 21` spikes to **`38,955` conflicts (`1,270` cuts, `0.78 s`)** at `(12, 7)`, **`58,778` conflicts (`1,847` cuts, `1.34 s`)** at `(13, 7)` (nearly `4×` harder than every leaf in the 10-leaf pilot!), and **`23,332` conflicts (`0.58 s`)** at `(21, 7)`. Expanding the `r0 = 7` profile split from `n = 14..20` to `n = 12..21` drops `(12, 7)` to `≤ 6,838` conflicts (`5.7×` drop), `(13, 7)` to `≤ 11,756` conflicts (`5.0×` drop), and `(21, 7)` to `≤ 8,064` conflicts (`2.9×` drop), capping **all** tested leaves across all 7 bands at `≤ 16,585` conflicts (`≤ 0.47 s`).

3. **Exact Band-by-Band Breakdown of `leavesD6List` (`73` cells, `392` leaves):**

| Band `r0` | `n` Range | Cells | Mode (`LeafModeD6`) | Profiles / Per-Profile `n` Cap | Leaves |
|---:|---|---:|---|---|---:|
| `6` | `7..22` | 16 | `unsplit` (`not2a`, `T1` only) | All 9 covered jointly | **16** |
| `7` (low/hi) | `7..11, 22..26` | 10 | `unsplit` (`not2a`, `T1` only) | All 12 covered jointly | **10** |
| `7` (mid) | `12..21` | 10 | `light` (`not2a`, sel-`T2m`, `S11`) | All 12 profiles of `profiles6 7` | **120** |
| `8` | `8..30` | 23 | `light` (`not2a`, sel-`T2m`, `S11`) | All 9 profiles of `profiles6 8` | **207** |
| `9` | `9..14` | 6 | `light` (`not2a`, sel-`T2m`, `S11`) | `(0,4,3): 9..14` (6), `(0,5,2): 9..13` (5), `(1,4,2): 9..12` (4), `(1,3,3): 9..11` (3), `(2,3,2): 9..10` (2), `(3,2,2): 9` (1) | **21** |
| `10` | `10..12` | 3 | `light` (`not2a`, sel-`T2m`, `S11`) | `(0,4,4): 10..12` (3), `(0,5,3): 10..12` (3), `(1,4,3): 10..12` (3), `(2,3,3): 10` (1) | **10** |
| `11` | `11..13` | 3 | `light` (`not2a`, sel-`T2m`, `S11`) | `(0,5,4): 11..13` (3), `(1,4,4): 11..13` (3) | **6** |
| `12` | `12..13` | 2 | `r12Light` (`(0,5,5)` + `b1Zero`) | Unique profile `(0,5,5)`: `12..13` (2) | **2** |
| **Total** | — | **73** | — | — | **392** |

*(Note: `(7, 6)` and `(7, 7)` are trivially edge-infeasible since $\binom{7}{2} - 2(7-r_0) \le 21$ and resolve in `0` conflicts / `0.001 s`, retained in `casesD6C6` exactly as `(7, 5)` was retained in `casesD5C6` to keep `mem_casesD6C6_iff` uniform.)*

### 2.2 Completeness Argument (Every Counterexample Hits a Leaf in `leavesD6List`)

Let $G$ be any finite simple $C_6$-free graph on `Fin N` with $\Delta(G) \le 6$ and a strong clique $C \subseteq E(G)$ of size $|C| \ge 21$:
1. **Hereditary Reduction (`strong_clique_reduction6_c6`, `T = 21 ≥ 1`):** Deleting isolated vertices of $H = (V, C)$ and picking an edge $e_0 = \{0, 1\} \in C$ minimizing $r_0 = |N_G[u] \cup N_G[v]|$ yields a `ReducedWitnessC6 6 21` `w₀` on `Fin w₀.n'` with `C6Free w₀.G'`, $2 \le w_0.r_0 \le 12$, $21 \le 6(w_0.r_0 - 2) + 1 \implies w_0.r_0 \ge 6$, $2 \cdot 21 \le 6 w_0.n' \implies w_0.n' \ge 7$, and $w_0.r_0 \le w_0.n'$.
2. **General `lemma4_bounds_6_21` (`151` cells):** Combining `lemma3_master_budget`, `lemma4_b_all_eq`, and `lemma4_O_bound` ($\Delta = 6 \ge 3$) restricts $(w_0.n', w_0.r_0)$ to `casesD6` (`151` cells: `maxND6 = 22, 26, 30, 31, 32, 33, 34` for `r0 = 6..12`).
3. **Orientation & Profile Sorting (`orientAnchorDeg` + `sort_stage1_inv` + `sort_stage3_inv`):**
   - Applying `orientAnchorDeg` on plain `ReducedWitness` (swapping $0 \leftrightarrow 1$ iff $\deg(0) < \deg(1)$) enforces $\deg(1) \le \deg(0)$ while preserving $n'$, $r_0$, $k_{11}$, and `C6Free` (no `ReducedWitness6.hseed_orient` conflict, identical to `Swap01D5.lean`).
   - Stage-1 sorting permutes $S = \{2, \dots, r_0 - 1\}$ into contiguous blocks $S_{11} \sqcup S_{10} \sqcup S_{01}$ satisfying `SB1` and $k_{11} + k_{10} + k_{01} = r_0 - 2$, $k_{11} + k_{10} \le 5$, $k_{11} + k_{01} \le 5$, and $k_{01} \le k_{10}$ (from $\deg(1) \le \deg(0)$), placing $(k_{11}, k_{10}, k_{01}) \in \text{profiles6 } r_0$.
   - Stage-3 sorting permutes $O = \{r_0, \dots, n' - 1\}$ into lex-decreasing order of $S$-adjacency vectors (`SB2`), preserving $n', r_0, (k_{11}, k_{10}, k_{01})$, and `C6Free`, yielding `sw : ProfileSortedWitness 6 21`.
4. **$C_6$-Free `(e1) + (e2) + (e2-r9)` Cell & Profile Pruning (`73` cells, exact `r0 = 9..12` bounds):**
   - Because $r_0 \ge 9 = \Delta + 3$, generic `(e1)` (`no_P3_in_O_of_c6Free`, already proved for all $\Delta, T$) gives $\deg_O(o) \le 1$ for all $o \in O$.
   - Applying `(e2)` (§3.5) and `(e2-r9)` (§3.6) directly to `sw` (where $k_{10} \ge k_{01}$ is already oriented!) proves:
     - $r_0 = 12$: $|O| \le 1 \implies n' \le 13$ (and `reduced_regular_at_two_delta` forces $(k_{11}, k_{10}, k_{01}) = (0, 5, 5)$).
     - $r_0 = 11$: $|O| \le 2 \implies n' \le 13$.
     - $r_0 = 10$: $|O| \le 2 \implies n' \le 12$, and $(k_{11}, k_{10}, k_{01}) = (2, 3, 3) \implies |O| = 0$ ($n' = 10$).
     - $r_0 = 9$: $|O| \le \text{maxO\_r9}(k_{11}, k_{10}, k_{01}) \in \{5, 4, 3, 2, 1, 0\}$ ($n' \le 14$, shrinking `r0 = 9` from `138` to `21` leaves).
   - Thus `(sw.n', sw.r₀) ∈ casesD6C6` (73 cells) together with the per-profile caps at `r0 ∈ {9, 10}`.
5. **Leaf Exhaustiveness (`leavesD6List_covered`):**
   - For `r0 = 6` (`n ∈ 7..22`) and `r0 = 7` (`n ∈ 7..11 ∪ 22..26`), `leavesD6List` contains an `unsplit` leaf for every $n$; `LeafCompat` imposes no constraint on $(k_{11}, k_{10}, k_{01})$, so all profiles are covered.
   - For `r0 = 7` (`n ∈ 12..21`) and `r0 = 8` (`n ∈ 8..30`), `leavesD6List` contains a `light` leaf for every `(n, p)` with `p ∈ profiles6 r0`.
   - For `r0 = 9` and `r0 = 10`, `leavesD6List` contains a `light` leaf for every `(n, p)` with `n ≤ r0 + maxO(r0, p)`, discharged directly by the proved `(e2-r9)` / `(e2)` profile bounds.
   - For `r0 = 11` (`n ∈ 11..13`), `leavesD6List` contains a `light` leaf for both profiles `(0, 5, 4)` and `(1, 4, 4)`.
   - For `r0 = 12` (`n ∈ 12..13`), `leavesD6List` contains an `r12Light` leaf (`LeafCompat` requires only `sw.r₀ = 12`), and `r12LightBaseCNF_sound` derives `(0, 5, 5)` and `b1Zero` from `reduced_regular_at_two_delta`.
   - Each per-shard coverage check is proved by `rfl` on small explicit key lists (`≤ 60` keys per shard, identical to `LeavesD5.lean`), avoiding any large-term kernel `decide`. Every witness therefore maps to some `p ∈ leavesD6List` with `LeafCompat sw p`, completing the cover. $\square$

### 2.3 Hybrid (`LD7` Analytical Lemmas at $\Delta = 6$ + Residual SAT) vs. Full `ReducedWitness` Batch

We systematically audited every analytical lemma of `LD7` ($\Delta \ge 7$) at $\Delta = 6$ (using [`d67/ROUTES.md`](file:///workspace/research/STRC6/d67/ROUTES.md#L76-L92), [`d6/FEASIBILITY_CRITIQUE.md`](file:///workspace/research/STRC6/d6/FEASIBILITY_CRITIQUE.md#L250-L260), and `/tmp/d6plan/verify_math.py`) to determine whether a Tutte–Berge hybrid is smaller than the full `ReducedWitness` batch:

| Tutte–Berge Case ($\Delta = 6, T = 21$) | Status of `LD7` / `LD8` / `LD3` Analytical Lemma at $\Delta = 6$ | Residual if Offloaded to SAT |
|---|---|---|
| `\|U\| = 5, B = ∅` | **HOLDS verbatim** (`LD3.case_U5_compl_maxdeg_le_one`, margin `0`) | `0` leaves |
| `\|U\| = 5, B ≠ ∅` | **FAILS `LD7`** (`126` canonical tuples fail `P3W+P3U+2K2`; closing needs new `M2_p3weak` + 3-tuple bridge proof, `~400–500` new Lean LOC) | `0` leaves (only after new proof) |
| `\|U\| = 4, C_0 = ∅` | **HOLDS** (`LD8` Lem. C14 `P9-C`, budget `3, c_x = 0`, `0` surv) | `0` leaves |
| `\|U\| = 4, C_0 ∈ {K_3, K_2, P_3}` | **ALL 3 FAIL** (`K_3`: `25 > 20`; `K_2`: `868` `M2` surv; `P_3`: `39,677` `M2` surv; $G_3^{(2)}$ hits `19 = 20 - 1`) | `~25–32` `FixedW` leaves (`n ≤ 22`) |
| `\|U\| = 3` | **FAILS by `+4..+5`** (`18 + 6 = 24 > 20`; needs `\|E(H-U)\| ≤ 2`, leaving `~35+` `{C_6, ExtR3}`-free `H[W]` graphs with `3..7` edges) | `~90–120` `FixedW` leaves + **huge Lean catalog exhaustiveness proof** |
| `\|U\| = 2, 1, 0` | **ALL 3 FAIL by `+6, +7, +9`** (`24, 24, 25 > 20`; hundreds of `7, 9, 11`-vertex graphs — infeasible to catalog in `FixedW`) | Must fall back to **`ReducedWitness` capped at `n' ≤ 21`**! |

#### Exact Quantitative Comparison of the Three Sound Architectures

| Metric | **Architecture A: Stage 3b+ `ReducedWitness` (SELECTED)** | Architecture B: Stage 4 (`+ n' ≤ 24` cap via `CCKP43`+TB+Step 5) | Architecture C: Full Tutte–Berge Hybrid (`FixedW` on `\|U\|∈{3,4}` + `RW (n'≤21)` on `\|U\|≤2`) |
|---|---:|---:|---:|
| **Total SAT Leaves** | **`392`** (`73` cells) | `336` (`65` cells; drops `56` trivial `0`-cut `< 0.1 s` leaves) | **`~392–422`** (`272` `RW n'≤21` + `~120–150` `FixedW`!) |
| **Hard Mid-Band Leaves Kept** | Same `r0 = 6..9` (`n ≤ 21`) | Same `r0 = 6..9` (`n ≤ 21`) | **STILL keeps ALL 272 `RW n'≤21` leaves** (including EVERY hard `r0=6,7,8,9` leaf!) |
| **Max CNF (Vars / Cl, sel-`T2m`)** | `12,265 / 52,081` (`0.04 s`, `79` conf) | `8,263 / 35,447` (`0.28 s`, `6.8k` conf) | `6,532 / 25,778` (`RW`) + `~4,500 / 12k` (`FixedW`) |
| **Number of Lean SAT Bridges** | **1** (`ReducedWitness` only) | 1 (`ReducedWitness` only) | **2** (`ReducedWitness` + `FixedW` + `lex_ge` on $I_0$) |
| **New Lean Proof LOC** | **`~2,500–2,800` new $\Delta=6$ LOC** *(+ optional `Core/`+`Init` port for `VmRSS ≤ 950 MB`, §5)* | `+~350` LOC (`CCKP43`+TB+Step 5 `n'≤24` bridge) | **`+~1,600–2,200` extra LOC** (`\|U\|=5` $\Delta=6$, `ExtR3`, `~35`-graph `\|U\|=3` catalog, `FixedW` bridge) |
| **Coupling to Legacy `CCKP43`/`LD3`/`LD7`** | **ZERO** *(allows 100% `module`+`--setup` `VmRSS ≤ 950 MB`!)* | **YES** *(breaks `module`+`--setup` isolation $\to$ `VmRSS ~1.9 GB`!)* | **YES** *(imports `CCKP43`/`LD3`/`LD8`/`LD7` $\to$ `VmRSS ~1.9 GB`!)* |

**Decision (Picking the Smaller Sound Design):**
1. **Reject Architecture C (Full Tutte–Berge Hybrid):** Because `|U| ≤ 2` fails analytically by `+6..+9` and cannot be cataloged in `FixedW`, routing `|U| ≤ 2` back to `ReducedWitness` (`n' ≤ 21`) **already requires `272` `ReducedWitness` leaves covering 100% of the hard mid-band leaves** (`r0 = 6: 15`, `r0 = 7: 92`, `r0 = 8: 126`, `r0 = 9: 21`, `r0 = 10..12: 18`, verified in `/tmp/d6plan/verify_math.py`). Adding `~120–150` `FixedW` leaves for `|U| ∈ {3, 4}` makes the hybrid **larger in leaf count (`~392–422` vs `392`) AND ~2× larger in Lean code** while doubling bridge complexity.
2. **Select Architecture A (Stage 3b+ Full `ReducedWitness`, `73` cells / `392` leaves) over Architecture B (Stage 4 `n' ≤ 24` cap):** Although `/tmp/d6plan/verify_math.py` §4 discovered an elementary `n' ≤ 24` proof using `CCKP43` ($\mu(H) \le 5$) + Tutte–Berge + Step 5 **even without closing `|U| = 5` at $\Delta = 6$**, the `56` tail leaves (`n = 25..30`) that Stage 4 removes are completely trivial (`0` cuts, `79–1,542` conflicts, `0.04–0.08 s` in PySAT!). Avoiding `CCKP43`/`LD3` keeps `d6sat` **100% self-contained in Lean `v4.33.1` `module` + `--setup` mode**, which is the exact enabler for keeping total Lean `VmRSS ≤ 1,000 MB` (§5). Stage 4 (`n' ≤ 24`) is retained solely as a zero-risk fallback if the future LRAT pilot ever saw `cake_lpr` RSS `> 800 MB` on `n = 25..30`.

---

## (3) Encoding Changes vs. $\Delta = 5$ (`CNFC6_D5`) — Exact Definitions & Soundness Proof Sketches

Relative to audited PR #152 ([`CNFC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/CNFC6_D5.lean), [`BridgeD5.lean`](file:///workspace/research/STRC6/d5_batch/BridgeD5.lean), [`OPathFreeD5.lean`](file:///workspace/research/STRC6/d5_lemmas/OPathFreeD5.lean)), the $\Delta = 6, T = 21$ encoding (`CNFC6_D6`) makes **six** targeted upgrades (plus replacing `r10Light` `(0, 4, 4)` with `r12Light` `(0, 5, 5)` and changing `D = 5, T = 16` $\to$ `D = 6, T = 21`). Every single change has a short, self-contained Lean soundness proof:

```lean
inductive LeafModeD6 where
  | unsplit : LeafModeD6
  | light (k11 k10 k01 : ℕ) (useT2m : Bool) : LeafModeD6
  | r12Light : LeafModeD6
```

### 3.1 `not2a` — Disabling Cubic `T2a` Anchor Cuts Everywhere
- **Change vs. $\Delta = 5$:** In `CNFC6_D5`, `unsplitAnchorC6Tuples` and `profAnchorC6Tuples` emitted `T2a` tuples `(z, a, o1, o2, o3, b)` scaling as $\Theta(|N_z|^2 |O|^3)$ (disabled only on `r0 = 7, n = 19..21`). At $\Delta = 6$, `T2a` explodes to `133k–236k` clauses on `r0 = 8` (`n = 30`) and `148k` on `(26, 7)` unsplit (`FEASIBILITY_CRITIQUE.md` §2.1). In `CNFC6_D6`, `T2a` is **removed globally** (`not2a` on all 392 leaves); `unsplit` emits `T1` only, and `light`/`r12Light` emit `T1 + T2b + (if useT2m then T2m else [])`.
- **Soundness Proof Sketch:** Trivial (zero extra proof obligation). Dropping `T2a` omits clauses from `c6CutClauses`, yielding a strictly weaker CNF; any satisfying assignment `σ` of the base CNF + remaining valid `C6` cuts remains satisfying.

### 3.2 `T2m` — Upfront Anchor-`O`-`S`-`O` 6-Cycle Cuts (Selective: `useT2m := (k11 == 0 ∧ n ≤ 24)`)
- **Definition:** For each anchor $z \in \{0, 1\}$ with $S$-neighborhood $N_z$ ($N_0 = S_{11} \cup S_{10}$, $N_1 = S_{11} \cup S_{01}$), each ordered pair $(a, b) \in \text{orderedPairs}(N_z)$ ($a < b$), each ordered pair of distinct outside vertices $o_1, o_2 \in O = [r_0, n)$, and each bridge vertex $c \in S \setminus \{a, b\}$, emit the 6-tuple:
  $$t = (z,\, a,\, o_1,\, c,\, o_2,\, b) \;\longmapsto\; \neg e(z, a) \lor \neg e(a, o_1) \lor \neg e(o_1, c) \lor \neg e(c, o_2) \lor \neg e(o_2, b) \lor \neg e(b, z).$$
  We enable `useT2m := true` **only when `k11 == 0 ∧ n ≤ 24`** (including `r12Light`, where $|O| \le 1$ so `T2m` is empty anyway). As verified in `/tmp/d6plan/check_selective_t2m.py`, on `k11 ≥ 1` leaves `S11` binary clauses already dominate (`(30, 8)(4, 1, 1)` drops from `89,041 → 52,081` clauses with the exact same `79` conflicts), and on `n ≥ 25` `k11 = 0` tail leaves `(30, 8)(0, 5, 1)` drops from `59,591 → 41,111` clauses (`678` conflicts, `0.05 s`).
- **Soundness Proof Sketch:** Zero new bridge lemma required!
  1. `T2m` is appended inside `profAnchorC6TuplesD6` and passed through `(anchorC6TuplesD6 p ++ p.extraCuts).filter (validC6Tuple p.n)`, identical to `T1` and `T2b` in `CNFC6_D5`.
  2. Every emitted tuple `(z, a, o1, c, o2, b)` automatically passes `validC6Tuple p.n`: $z \in \{0, 1\}$, $a, b, c \in [2, r_0)$ pairwise distinct ($a < b$ from `orderedPairs`, $c \neq a, c \neq b$ by filter), and $o_1, o_2 \in [r_0, n)$ distinct ($o_1 \neq o_2$ by filter), so all 6 vertices are $< n$ and pairwise disjoint across the three index bands $\{0, 1\}$, $[2, r_0)$, $[r_0, n)$.
  3. By `filter_validC6Tuple_all` and `c6CutClausesD6_sound` (already proved verbatim in [`BridgeD5.lean`](file:///workspace/research/STRC6/d5_batch/BridgeD5.lean#L60-L110)), falsifying all 6 negative literals in `baseAssign sw.n' sw.G' sw.C'` yields an injective cyclic map `Fin 6 → Fin sw.n'` contradicting `C6Free sw.G'`. When `useT2m = false`, `T2m = []` is vacuously satisfied. $\square$

### 3.3 `S11` — Clean Disjoint Binary Bridge Clauses (`k11 ≥ 1`)
- **Definition (`s11BridgeClausesD6 n r0 k11 k10 k01`):** Let $S_{11} = [2, 2+k_{11})$, $S_{10} = [2+k_{11}, 2+k_{11}+k_{10})$, $S_{01} = [2+k_{11}+k_{10}, r_0)$, and $O = [r_0, n)$. Emit binary clauses $[\neg \text{eLit } n\, o\, a,\, \neg \text{eLit } n\, o\, b]$ for every $o \in O$ and every pair $(a, b)$ in the **pairwise-disjoint** union:
  - **Block 1 (`k11 ≥ 1`):** $(a, b) \in S_{10} \times S_{01}$;
  - **Block 2 (`k11 ≥ 2`):** $(a, b) \in S_{10} \times S_{11}$;
  - **Block 3 (`k11 ≥ 2`):** $(a, b) \in S_{01} \times S_{11}$;
  - **Block 4 (`k11 ≥ 3`):** $(a, b) \in \text{orderedPairs}(S_{11})$ ($a < b$).
  *(Verified in `/tmp/d6plan/verify_math.py` §2 across all 43/43 profiles of `r0 = 6..12`: produces the exact same clause set as iterating over all $(s^*, a, b)$ with deduplication, with **0 duplicate clauses** and deterministic Lean/Python ordering!)*
- **DIMACS Validity Sketch (`s11BridgeClausesD6_valid`):** Under $2 \le r_0 \le n$ and $k_{11} + k_{10} + k_{01} = r_0 - 2$, every index $o \in [r_0, n)$ and $a, b \in [2, r_0)$ satisfies $< n$, so `(eLit_valid ...).neg` proves `ValidCNF (baseTop n) (s11BridgeClausesD6 n r0 k11 k10 k01)`.
- **Soundness Proof Sketch (`s11BridgeClausesD6_sound`):** Given `sw : ProfileSortedWitness Δ T` and `hC6 : C6Free sw.G'`, suppose a binary clause $[\neg \text{eLit } n\, o\, a,\, \neg \text{eLit } n\, o\, b]$ evaluates to `false` under `baseAssign sw.n' sw.G' sw.C'`. Then `sw.G'.Adj o a` and `sw.G'.Adj o b`. In each of the four blocks, pick an explicit witness $s^* \in S_{11} \setminus \{a, b\}$:
  - *Block 1 ($a \in S_{10}, b \in S_{01}, k_{11} \ge 1$):* Take $s^* = 2 \in S_{11}$. Then `Adj 0 s*`, `Adj s* 1` (`hk11_adj`), `Adj 0 a` (`hk10_adj`), `Adj 1 b` (`hk01_adj`).
  - *Block 2 ($a \in S_{10}, b \in S_{11}, k_{11} \ge 2$):* Take $s^* = \text{if } b = 2 \text{ then } 3 \text{ else } 2 \in S_{11} \setminus \{b\}$. Then `Adj 0 s*`, `Adj s* 1`, `Adj 0 a` (`hk10_adj`), `Adj 1 b` (`hk11_adj`).
  - *Block 3 ($a \in S_{01}, b \in S_{11}, k_{11} \ge 2$):* Swap roles of $(a, b)$: take $s^* = \text{if } b = 2 \text{ then } 3 \text{ else } 2 \in S_{11} \setminus \{b\}$. Then `Adj 0 s*`, `Adj s* 1`, `Adj 0 b` (`hk11_adj`), `Adj 1 a` (`hk01_adj`).
  - *Block 4 ($a < b \in S_{11}, k_{11} \ge 3$):* Take $s^* \in \{2, 3, 4\} \setminus \{a, b\}$ (exists by pigeonhole since $k_{11} \ge 3$). Then `Adj 0 s*`, `Adj s* 1`, `Adj 0 a`, `Adj 1 b` (all `hk11_adj`).
  In every block, the 6 vertices `(0, s*, 1, b', o, a')` (with `(a', b') = (a, b)` in Blocks 1,2,4 and `(b, a)` in Block 3) lie in $\{0, 1\} \sqcup S \sqcup O$ with $s^*, a', b' \in S$ pairwise distinct, so all 15 inequalities hold by `omega`, and all 6 cycle edges hold in `sw.G'`, contradicting `c6Free_not_cycle6 hC6`. Since all literals have var `< baseTop sw.n'`, `evalCNF_congr_lt` transfers satisfaction to the extended assignment `σ` of `lightBaseCNF_sound`. $\square$

### 3.4 `(e1)` — Generic $P_3$-Free $O$ (`r0 ≥ Δ + 3 = 9`, `151 → 112` Cells)
- **Statement:** For any `w : ReducedWitness Δ T` with `C6Free w.G'` and `Δ + 3 ≤ w.r₀`, $G'[O]$ contains no 3-vertex path $P_3$ (`no_P3_in_O_of_c6Free`), hence every $o \in O$ has $\deg_O(o) \le 1$ (`c6free_deg_O_le_one`) and $\deg_S(o) \ge (r_0 - \Delta) - 1$.
- **Soundness Proof Sketch:** **Already formally proved for arbitrary $\Delta, T$** in [`OPathFreeD5.lean`](file:///workspace/research/STRC6/d5_lemmas/OPathFreeD5.lean#L619-L761) (zero $\Delta = 5$ specialization!):
  1. *Lemma E1 (`c6free_O_edge_dichotomy`):* For any edge $o_1 o_2 \in E(G'[O])$, $(N(o_1) \cup N(o_2)) \cap S$ lies entirely in $S_{10}$, or entirely in $S_{01}$, or is a singleton $\{s^*\} \subseteq S_{11}$ (otherwise a `T1` 6-cycle $0 - a - o_1 - o_2 - b - 1 - 0$ or $0 - a - o_1 - b - 1 - s^* - 0$ arises).
  2. *Lemma E2 (`c6free_O_P3_unique_nbr`):* For any $P_3$ $o_1 - o_2 - o_3$ in $G'[O]$, $N(o_1) \cap S = N(o_3) \cap S = \{a\}$ is a common singleton (otherwise distinct $a \in N(o_1) \cap S$, $b \in N(o_3) \cap S$ share an anchor $z \in \{0, 1\}$ by E1, creating $z - a - o_1 - o_2 - o_3 - b - z$).
  3. *Lemma E3 (`no_P3_in_O_of_c6Free`):* Since $\deg_S(o_1) = 1$ and $\deg(o_1) \ge r_0 - \Delta \ge 3$, $o_1$ has $\ge 2$ neighbors $u_1, u_2 \in O$, all sharing a unique $S$-neighbor $b$. If $b = a$, $u_1, u_2$ are common neighbors of the clique edge $a o_1 \in C'$ (`w.houtside_to_S`), violating `reduced_defect_inequality`; if $b \neq a$, either $u_1 u_2 \in E$ gives $z - a - o_1 - u_1 - u_2 - b - z$, or $u_2$ has another $O$-neighbor $w' \neq o_1, u_1$ with $N(w') \cap S = \{a\}$, giving $a - o_1 - u_1 - b - u_2 - w' - a$. $\square$

### 3.5 `(e2)` — Constant $|O|$ Bounds for $r_0 \in \{10, 11, 12\}$ (`112 → 85` Cells)
- **Statement (for `sw : ProfileSortedWitness 6 21` with `C6Free sw.G'`):**
  - $r_0 = 12 \implies |O| \le 1$ ($n' \le 13$);
  - $r_0 = 11 \implies |O| \le 2$ ($n' \le 13$);
  - $r_0 = 10 \implies |O| \le 2$ ($n' \le 12$), and $k_{11} \ge 2 \implies |O| = 0$ (eliminating `(11,10),(12,10)` for `(2,3,3)`).
- **Two Elementary Reusable Helper Lemmas (valid for ALL `sw : ProfileSortedWitness Δ T`, `C6Free sw.G'`):**
  - **Lemma `(e2-i)` (`t2m_common_nbr_dichotomy`):** For $z \in \{0, 1\}$ (with $A_z = N(z) \cap S$), distinct $o_1, o_2 \in O$, and any $c \in N(o_1) \cap N(o_2) \cap S$: there cannot exist distinct $a \in (N(o_1) \cap A_z) \setminus \{c\}$ and $b \in (N(o_2) \cap A_z) \setminus \{c\}$ (else $z - a - o_1 - c - o_2 - b - z$ is a $C_6$). Consequence:
    - If $c \notin A_z$ and $N(o_1) \cap A_z, N(o_2) \cap A_z$ are both nonempty, then $N(o_1) \cap A_z = N(o_2) \cap A_z = \{a\}$ (singleton!).
    - If $c \in A_z$ and $|N(o_1) \cap A_z| \ge 2, |N(o_2) \cap A_z| \ge 2$, then $N(o_1) \cap A_z = N(o_2) \cap A_z = \{c, a\}$ (size 2; in particular impossible if either has size $\ge 3$!).
  - **Lemma `(e2-ii)` (`s11_nbr_trichotomy`):** Immediate set-level corollary of `s11BridgeClausesD6_sound`:
    - If $k_{11} = 1$: every $o \in O$ has $N(o) \cap S \subseteq A_0$ or $N(o) \cap S \subseteq A_1$.
    - If $k_{11} = 2$: every $o \in O$ has $N(o) \cap S \subseteq S_{10}$, or $\subseteq S_{01}$, or $\subseteq S_{11}$.
    - If $k_{11} \ge 3$: every $o \in O$ has $N(o) \cap S \subseteq S_{10}$, or $\subseteq S_{01}$, or ($N(o) \cap S \subseteq S_{11} \land |N(o) \cap S| \le 1$).
- **Soundness Proof Sketch (`e2_O_bounds_d6`, verified exhaustively in `/tmp/d6plan/verify_math.py` §3):**
  1. **Step 1 ($E(G'[O]) = \emptyset$ for all $r_0 \in \{10, 11, 12\}$):** Suppose $o_1 o_2 \in E(G'[O])$. By `(e1)`, $\deg_O(o_i) = 1$, so $\deg_S(o_i) \ge (r_0 - 6) - 1 \ge 3$. By Lemma E1 (`c6free_O_edge_dichotomy`), $(N(o_1) \cup N(o_2)) \cap S \subseteq A \in \{S_{10}, S_{01}\}$ (not a singleton since $\deg_S \ge 3$). Since $|A| \le 5$, pigeonhole gives $|N(o_1) \cap N(o_2) \cap A| \ge 3 + 3 - 5 = 1$, contradicting `(e2-i)` on the anchor $z$ with $A \subseteq A_z$ (as $|N(o_i) \cap A_z| \ge 3$). Thus $\deg_S(o) = \deg(o) \ge r_0 - 6$ for all $o \in O$.
  2. **Step 2 ($r_0 = 12 \implies |O| \le 1$):** Here $k_{11} = 0$, $|S_{10}| = |S_{01}| = 5$, and every $o \in O$ has $\deg_S(o) = 6$, so $o$ hits BOTH $S_{10}$ and $S_{01}$. Two distinct $o_1, o_2 \in O$ have $6 + 6 = 12 > 10 = |S|$, hence share $c \in S$. WLOG $c \in S_{10}$ ($c \notin S_{01}$); `(e2-i)` on $z = 1$ forces $|N(o_1) \cap S_{01}| = 1$, whence $|N(o_1) \cap S_{10}| = |N(o_2) \cap S_{10}| = 5$, contradicting `(e2-i)` on $z = 0$ (since $5 \ge 3$).
  3. **Step 3 ($r_0 \in \{10, 11\} \implies |O| \le 2$, and $k_{11} \ge 2 \implies |O| = 0$):** Every $o \in O$ has $\deg_S(o) \ge 4$ and $|S| \le 9$.
     - *If $k_{11} \ge 2$ (`(2,3,3)` at $r_0 = 10$):* `(e2-ii)` gives $\deg_S(o) \le \max(|S_{10}|, |S_{01}|, 2) = 3 < 4$, so $|O| = 0$.
     - *If $k_{11} = 1$:* `(e2-ii)` puts every $o \in O$ inside $A_0$ or $A_1$ (each of size $\le 5$). Two vertices in the same $A_z$ have $4 + 4 > 5$, contradicting `(e2-i)` on $z$. Thus $|O| \le 1 + 1 = 2$.
     - *If $k_{11} = 0$ ($|S_{10}| \le 5, |S_{01}| \le 4$):* Partition $O$ into *pure-0* ($N \cap S_{01} = \emptyset$), *pure-1* ($N \cap S_{10} = \emptyset$), and *mixed* (hits both).
       - At most 1 pure-0 ($4 + 4 > 5$, `(e2-i)` on $z = 0$) and at most 1 pure-1 ($4 + 4 > 4$, `(e2-i)` on $z = 1$).
       - **Two-anchor mixed disjointness:** Any two mixed $o_1, o_2$ are **disjoint in $S$**: if they share $c \in S_{10}$ ($c \notin S_{01}$), `(e2-i)` on $z = 1$ forces $N(o_1) \cap S_{01} = N(o_2) \cap S_{01} = \{y\}$ (size 1); then $y \in N(o_1) \cap N(o_2) \cap S_{01}$ ($y \notin S_{10}$) via `(e2-i)` on $z = 0$ forces $N(o_1) \cap S_{10} = N(o_2) \cap S_{10} = \{x\}$ (size 1), giving $\deg_S(o_1) = 2 < 4$, contradiction! Symmetrically if $c \in S_{01}$.
       - If $|O| \ge 3$: (a) if a pure-0 vertex $o_0$ exists ($|N(o_0) \cap S_{10}| \ge 4$), every other $o \in O \setminus \{o_0\}$ has $|N(o) \cap S_{10}| \le 1$ (if disjoint from $N(o_0)$, $\le 5 - 4 = 1$; if sharing $c \in S_{10}$, `(e2-i)` on $z = 0$ forces $|N(o) \cap S_{10}| = 1$ since $|N(o_0) \cap S_{10}| \ge 4 \ge 3$), hence $|N(o) \cap S_{01}| \ge 3$; two such vertices have $3 + 3 = 6 > 4 \ge |S_{01}|$, violating `(e2-i)` on $z = 1$! (b) Symmetrically if a pure-1 vertex exists ($3 + 3 = 6 > 5 \ge |S_{10}|$, violating `(e2-i)` on $z = 0$). (c) Otherwise all $\ge 3$ vertices are mixed, hence pairwise disjoint in $S$, needing $|S| \ge 3 \cdot 4 = 12 > 9$, contradiction! $\square$

### 3.6 `(e2-r9)` — Exact Per-Profile $|O|$ Caps at $r_0 = 9$ (`85 → 73` Cells, `108 → 21` `r0 = 9` Leaves)
- **Statement (for `sw : ProfileSortedWitness 6 21` with `C6Free sw.G'`, `sw.r₀ = 9`, `sw.k01 ≤ sw.k10`):**
  - `(0, 4, 3) → |O| ≤ 5`; `(0, 5, 2) → |O| ≤ 4`; `(1, 4, 2) → |O| ≤ 3`; `(1, 3, 3) → |O| ≤ 2`; `(2, 3, 2) → |O| ≤ 1`; `(3, 2, 2) → |O| = 0`.
- **Soundness Proof Sketch (`e2_r9_profile_bounds_d6`, verified exact in `/tmp/d6plan/verify_math.py` §3):**
  At $r_0 = 9$, $|S| = 7$, $d_{\min} = 3$, and clique-edge defect is $\le 2\Delta - r_0 = 3$. By `(e1)`, partition $O = O_{\text{match}} \sqcup O_{\text{iso}}$ where $\deg_O = 1, \deg_S \ge 2$ on $O_{\text{match}}$ and $\deg_O = 0, \deg_S \ge 3$ on $O_{\text{iso}}$.
  1. **Part 1 — Matched-edge structure (`|O_match| ≤ 2`, and `O_match = ∅` whenever `k10 ≤ 3`):**
     - For any edge $o_1 o_2 \in E(G'[O])$, Lemma E1 puts $(N(o_1) \cup N(o_2)) \cap S \subseteq A \in \{S_{10}, S_{01}\}$ (not a singleton since $\deg_S \ge 2$). If $N(o_1) \cap N(o_2) \cap A \neq \emptyset$, Lemma `(e2-i)` forces $N(o_1) \cap S = N(o_2) \cap S = \{c, a\}$ of size $2$, so $\deg(o_1) = 3$; then $o_1$'s clique neighbor $s_1 \in \{c, a\}$ (`w.houtside_to_S`) has common neighbor $o_2$ with $o_1$, giving defect $\ge (6 - 3) + 1 = 4 > 3$, contradicting `reduced_defect_inequality`!
     - Thus $A_1 := N(o_1) \cap S$ and $A_2 := N(o_2) \cap S$ are **disjoint** subsets of size $\ge 2$ inside $A$, forcing $|A| \ge 4$. Since $k_{01} \le k_{10}$ and $k_{11} + k_{10} + k_{01} = 7$, always $k_{01} \le 3 < 4$, so $A = S_{10}$ and **`O_match = ∅` for `(1,3,3)`, `(2,3,2)`, `(3,2,2)`** (where $k_{10} \le 3$)!
     - Suppose two disjoint matched edges $o_1 o_2, o_3 o_4$ existed, with disjoint pairs $(A_1, A_2)$ and $(B_1, B_2)$ of size $\ge 2$ inside $S_{10}$ ($|S_{10}| \le 5$). Since $|S_{10} \setminus (A_1 \sqcup A_2)| \le 1$ and $|S_{10} \setminus (B_1 \sqcup B_2)| \le 1$, neither $B_1, B_2$ can both miss $A_1$ (else $|B_1 \sqcup B_2| \le |S_{10} \setminus A_1| \le 3 < 4$) nor both miss $A_2$, and each $B_j$ hits $A_1 \cup A_2$. Thus the $2 \times 2$ intersection matrix $[A_i \cap B_j \neq \emptyset]$ has no zero row or column, hence contains a permutation matching: $\exists x \in A_1 \cap B_{\pi(1)}$ and $\exists y \in A_2 \cap B_{\pi(2)}$ (automatically $x \neq y$ since $A_1 \cap A_2 = \emptyset$), yielding the simple $C_6$ $x - o_1 - o_2 - y - o_{2+\pi(2)} - o_{2+\pi(1)} - x$, contradiction! Hence **`|O_match| ≤ 2`**.
  2. **Part 2 — Exact per-profile caps across all 6 profiles:**
     - `(3, 2, 2)`: $O_{\text{match}} = \emptyset$; `(e2-ii)` ($k_{11} = 3$) gives $\deg_S(o) \le \max(2, 2, 1) = 2 < 3 \implies |O| = 0$.
     - `(2, 3, 2)`: $O_{\text{match}} = \emptyset$; `(e2-ii)` ($k_{11} = 2$) forces $N(o) \cap S = S_{10}$ (size 3) for every $o \in O_{\text{iso}}$; two violate `(e2-i)` on $z = 0 \implies |O| \le 1$.
     - `(1, 3, 3)`: $O_{\text{match}} = \emptyset$; `(e2-ii)` ($k_{11} = 1$) puts each $o \in O_{\text{iso}}$ in $A_0$ or $A_1$ (each size 4); two in the same $A_z$ have $3 + 3 > 4$, violating `(e2-i)` $\implies |O| \le 2$.
     - `(1, 4, 2)`: $|A_0| = 5, |A_1| = 3$, so `(e2-ii)` + `(e2-i)` allow at most 1 vertex of $O_{\text{iso}}$ in $A_0$ and 1 in $A_1$ ($|O_{\text{iso}}| \le 2$). If $O_{\text{match}} = \emptyset$, $|O| \le 2 \le 3$. If a matched edge $o_1 o_2$ exists ($A_1 \sqcup A_2 = S_{10}$ of size $2 + 2 = 4$), any $A_0$-vertex $o_3 \in O_{\text{iso}}$ ($|N(o_3) \cap A_0| \ge 3$) must hit $A_1$ or $A_2$ (size 2), contradicting `(e2-i)` on $z = 0$ (since $3$ and $2$ sharing $x \in A_0$ always leave distinct $a \in N(o_3) \setminus \{x\}$ and $b \in A_j \setminus \{x\}$)! Thus at most the single $A_1$-vertex remains in $O_{\text{iso}}$, giving $|O| \le 2 + 1 = 3$.
     - `(0, 5, 2)` and `(0, 4, 3)`: Here $k_{11} = 0$, and the exact same two-anchor proof from Step 3 above shows **all mixed vertices in $O_{\text{iso}}$ are pairwise disjoint in $S$** (if mixed $o_1, o_2$ share $c \in S$, two applications of `(e2-i)` force $\deg_S(o_1) = 1 + 1 = 2 < 3$, contradiction!).
       - For `(0, 5, 2)`: no pure-1 ($|S_{01}| = 2 < 3$); at most 1 pure-0 ($3 + 3 > 5$); at most 2 mixed (disjoint in $S_{01}$, $|S_{01}| = 2$). If 2 mixed exist, each uses $1$ of $S_{01}$ and $\ge 2$ of $S_{10}$ ($\ge 4$ of $S_{10}$ total), so any pure-0 vertex ($\ge 3$ of $S_{10}$) hits one of them and dies by `(e2-i)` on $z = 0$! Hence $|O_{\text{iso}}| \le 2$, so $|O| \le 2 + 2 = 4$.
       - For `(0, 4, 3)`: at most 1 pure-0 ($3 + 3 > 4$), at most 1 pure-1 ($3 + 3 > 3$), and at most $\lfloor 7/3 \rfloor = 2$ mixed (pairwise disjoint of size $\ge 3$ in $|S| = 7$). If 2 mixed exist, together they use $\ge 6$ of $S$ and $\le 3$ of $S_{01}$, so $\ge 3$ of $S_{10}$, meaning one mixed vertex uses $\ge 2$ of $S_{10}$; any pure-0 vertex ($\ge 3$ of $S_{10}$) intersects it ($3 + 2 > 4$) and dies by `(e2-i)` on $z = 0$! Hence $|O_{\text{iso}}| \le 3$, so $|O| \le 2 + 3 = 5$. $\square$

### 3.7 `r12Light` (`r0 = 2Δ = 12`)
- **Change vs. $\Delta = 5$:** Identical to `r10Light` (`CNFC6_D5.lean:180–183`), parameterized cleanly at `D = 6, T = 21`: `lightBaseCNF n 12 6 21 0 5 5 ++ b1ZeroClausesD6 n 12` + `profAnchorC6TuplesD6 n 12 0 5 5 false`.
- **Soundness Sketch:** Identical to `r10LightBaseCNF_sound` (`BridgeD5.lean:287–309`): generic `reduced_regular_at_two_delta` (`BoundsD5.lean:16–41`) already works for arbitrary $\Delta$, yielding `sw.k11 = 0`, `sw.k10 = 5`, `sw.k01 = 5`, and `b1ZeroClausesD6_sound` directly. $\square$

---

## (4) Per-Job Memory, Disk, and Time Table (All Jobs Strictly Gated & Sequential)

### 4.1 Empirical Calibration: PySAT Conflicts $\to$ LRAT Size & `cake_lpr` RSS

To ground every `cake_lpr` RSS projection in measured box data rather than guesswork, `/tmp/d6plan/pilot_10leaves.py` ran the exact PySAT (`cadical195`) solver on four benchmark leaves from audited $\Delta = 5$ ([`d5_batch/BATCH_REPORT.md`](file:///workspace/research/STRC6/d5_batch/BATCH_REPORT.md#L109-L123)) alongside our $\Delta = 6$ leaves:

| Calibration Leaf ($\Delta = 5, T = 16$) | Vars / Clauses | Measured PySAT Conflicts / Wall | Measured LRAT (MB) (`BATCH_REPORT`) | Measured `cake_lpr` RSS (`BATCH_REPORT`) |
|---|---:|---:|---:|---:|
| `(16, 9)(0,4,3)` *(D5 worst outlier)* | `3,960 / 14,463` | **`82,087` / `2.45 s`** | `15.52 MB` (`6.37 MB` `.xz`) | **`935.9 MB`** (`801.0 MB` reenc) |
| `(15, 8)(0,4,2)` *(D5 hard mid-band)* | `3,205 / 10,504` | **`30,915` / `0.68 s`** | `~4.4 MB` (`~1.9 MB` `.xz`) | **`251.9 MB`** (`314.8 MB` reenc) |
| `(14, 8)(0,4,2)` *(D5 cut mid-band)* | `2,827 / 8,572` | **`18,457` / `0.46 s`** | `~2.5–3.5 MB` | **`295.9 MB`** (`271.9 MB` reenc) |
| `(20, 8)(0,3,3)` *(D5 large-clause tail)* | `5,395 / 25,240` | **`3,492` / `0.11 s`** | `~0.7 MB` (`~0.19 MB` `.xz`) | **`135.0 MB`** (`123.9 MB` reenc) |

**Calibration takeaway:** `cake_lpr` RSS scales primarily with active proof working-set size (roughly proportional to conflict count / raw LRAT size) plus a modest linear baseline in clause count (`~1.5–3 MB` per `1k` input clauses). Because **every single tested $\Delta = 6$ leaf in Stage 3b+ has `≤ 16,585` conflicts** (`5.0×` fewer than D5's `936 MB` `(16, 9)` leaf and `1.9×` fewer than D5's `252 MB` `(15, 8)` leaf!), and the largest clause count under selective `T2m` is `52,081` with only `79` conflicts, **all `cake_lpr` jobs are projected at `≤ 350–500 MB` — comfortably below the `≤ 800 MB` cap** (with depth-2/3 `CubeTree` C&C as an automatic trigger if the Phase 0 LRAT pilot ever observes any leaf `> 700 MB` `cake_lpr` RSS or `> 12 MB` raw LRAT).

### 4.2 Per-Job Memory, Disk, and Wall-Time Table (`Stage 3b+`, 73 Cells / 392 Leaves)

All jobs execute **strictly sequentially (1 heavy job at a time)**; SAT/`drat-trim`/`cake_lpr_safe` jobs gate via [`run_low_d5.sh`](file:///workspace/research/STRC6/run_low_d5.sh) (`need = 1200–1500` MB), and Lean jobs gate via [`run_low_lean_candidate_v3.sh`](file:///workspace/research/STRC6/run_low_lean_candidate_v3.sh) (`need_anon = 400–600` MB). **Zero** `.cnf`/`.lrat*`/`.olean` bytes are written on `/workspace`.

| Phase / Job Group | Leaves | Gate & Runner | Peak Process RSS (Est.) | Peak `/tmp/D6SAT` Disk (Transient / Persistent `.xz`) | `/workspace/STRC6/d6sat` Disk | Est. Wall Time |
|---|---:|---|---:|---:|---:|---:|
| **Phase 0: 10-Leaf LRAT Pilot** (`P1` ctrl + `P2..P10`, `/tmp/D6PILOT`) | 10 | `run_low_d5.sh 1200` | SAT `< 120 MB`; **`cake_lpr ≤ 350 MB`** | Transient `< 25 MB`; `.lrat.xz ~5–18 MB` | `< 0.1 MB` (JSON report) | **`~1.5–3 min`** |
| **Phase 1A: Lean `CNFSemantics`/`CNFCore` + `Core` + `d6_lemmas` + `Bridge` + `HairyK5` Build** (15 mods) | — | `run_low_lean_candidate_v3.sh 600` (`module`+`--setup`) | **Total `VmRSS ≤ 860 MB`** (`RssAnon ≤ 240 MB`) | `/tmp/D6SAT/olean` `~20–30 MB` | `~0.2 MB` (`.lean`) | `~1.5–2.5 min` |
| **Phase 1B: CEGAR + `drat-trim` Cut Pruning** (all 392 leaves, hardest-first) | 392 | `run_low_d5.sh 1200` | PySAT `< 100 MB`; `cadical`/`drat-trim < 200 MB` | Transient 1 leaf `< 10 MB`; `leaf_cache.json ~5 MB` | `0 MB` | `~4–9 min` |
| **Phase 1C: Sharded `CutsD6_*` (10 mods) + `LeavesD6_*` (2) + `EmitCore` (1) + `SoundnessC6_D6_*` (2) Build** | 392 | `run_low_lean_candidate_v3.sh 600` (`module`+`--setup`) | `Cuts`/`Leaves_Data` **`VmRSS ≤ 460 MB`**; `Soundness` **`≤ 940 MB`** (`RssAnon ≤ 260 MB`) | `/tmp/D6SAT/olean` `+~10–15 MB` | `~0.4 MB` (`.lean` cut tables) | `~1–2 min` |
| **Phase 1D: Sharded Lean DIMACS Emission + 392/392 SHA-256 Parity** (10 shards) | 392 | `run_low_lean_candidate_v3.sh 400` (`Init`-only!) | **`VmRSS ≤ 450 MB`** (`RssAnon ≤ 200 MB`) | `/tmp/D6SAT/cnf_lean/` **`~85–140 MB`** | `< 0.1 MB` (`lean_cnf_sha256.txt`) | `~0.5–1 min` |
| **Phase 2 (`r0 = 6` unsplit, `n = 7..22`)** (`max 5.6k / 17.7k`, `≤ 12.8k` conf) | 16 | `run_low_d5.sh 1200` | SAT `< 90 MB`; **`cake_lpr ≤ 220 MB`** | 1 raw `.lrat ≤ 4 MB`; `.xz ~2–7 MB` | manifest entries | `~0.5–1 min` |
| **Phase 2 (`r0 = 7` unsplit, `n = 7..11, 22..26`)** (`max 7.9k / 32.0k`, `≤ 13.6k` conf) | 10 | `run_low_d5.sh 1200` | SAT `< 110 MB`; **`cake_lpr ≤ 250 MB`** | 1 raw `.lrat ≤ 4 MB`; `.xz ~2–6 MB` | manifest entries | `~0.3–0.8 min` |
| **Phase 2 (`r0 = 7` split, `n = 12..21`)** (`max 5.8k / 20.5k`, `≤ 13.8k` conf) | 120 | `run_low_d5.sh 1200` | SAT `< 100 MB`; **`cake_lpr ≤ 320 MB`** | 1 raw `.lrat ≤ 6 MB`; `.xz ~15–45 MB` | manifest entries | `~2–6 min` |
| **Phase 2 (`r0 = 8` mid, `n = 8..24`)** (`max 8.3k / 35.4k`, `≤ 16.6k` conf) | 153 | `run_low_d5.sh 1500` | SAT `< 130 MB`; **`cake_lpr ≤ 450 MB`** | 1 raw `.lrat ≤ 8 MB`; `.xz ~25–85 MB` | manifest entries | `~4–12 min` |
| **Phase 2 (`r0 = 8` tail, `n = 25..30`, `useT2m=false`)** (`max 12.3k / 52.1k`, `≤ 7k` conf) | 54 | `run_low_d5.sh 1500` | SAT `< 150 MB`; **`cake_lpr ≤ 350 MB`** | 1 raw `.lrat ≤ 4 MB`; `.xz ~5–18 MB` | manifest entries | `~1–3 min` |
| **Phase 2 (`r0 = 9`, `(e2-r9)`, `n = 9..14`)** (`max 3.5k / 11.0k`, `≤ 8.4k` conf) | 21 | `run_low_d5.sh 1200` | SAT `< 80 MB`; **`cake_lpr ≤ 180 MB`** | 1 raw `.lrat ≤ 3 MB`; `.xz ~2–6 MB` | manifest entries | `~0.3–1 min` |
| **Phase 2 (`r0 = 10..12`, `(e2)`, `n = 10..13`)** (`max 3.7k / 18.1k`, `≤ 0.2k` conf) | 18 | `run_low_d5.sh 1200` | SAT `< 80 MB`; **`cake_lpr ≤ 120 MB`** | 1 raw `.lrat ≤ 1 MB`; `.xz ~0.5–2 MB` | manifest entries | `~0.2–0.5 min` |
| **Phase 3: Independent Re-Encode** (Totalizer + suffix-SB2, 392 + 3 mirrors + 3 SAT ctrls) | 398 | `run_low_d5.sh 1500` | SAT `< 160 MB`; **`cake_lpr ≤ 450 MB`** | Transient 1 leaf `< 10 MB` (deleted per leaf!) | `< 0.5 MB` (`reenc_manifest.json`) | `~10–25 min` |
| **Phase 4: Fresh Independent Audit** (cold `/tmp/D6AUDIT` rebuild + 392 re-emit + 392 LRAT replay + 10 tamper) | 392 | `run_low_lean_candidate_v3.sh 600` + `run_low_d5.sh 1500` | Lean **`≤ 920 MB`**; **`cake_lpr ≤ 450 MB`** | Transient `/tmp/D6AUDIT` `< 200 MB` (deleted at end) | `< 0.1 MB` (`AUDIT_D6.md`) | `~8–15 min` |
| **Grand Total (Full End-to-End Certification)** | **392** | **1 heavy job at a time** | **Lean `VmRSS ≤ 950 MB` (`RssAnon ≤ 260 MB`); `cake_lpr ≤ 500 MB` (cap `800 MB`)** | **Peak `/tmp`: `~250–350 MB` (`< 0.3%` of `117 GiB` free!)** | **`< 5 MB` (budget `< 25 MB`; `0` bytes W=29 reserve)** | **`~35–80 min` CPU** |

### 4.3 Mandatory Disk, Compression, and Manifest Protocol
1. **Zero large artifacts on `/workspace`:** `STRC6/d6sat/` stores **only** `.lean` source files, small Python driver scripts, `PLAN_D6.md` / `BATCH_REPORT_D6.md` / `AUDIT_D6.md`, and `manifests/{lean_cnf_sha256.txt, lean_lrat_xz_sha256.txt, lean_cert_manifest.json, reenc_manifest.json, results.jsonl.sha256, d6sat_artifacts.sha256}` (total `< 5 MB`, hard guard aborts at `≥ 25 MB` or if `/workspace` free drops `< 18.0 GiB`).
2. **Immediate per-leaf compression & raw-LRAT deletion on `/tmp`:** During Phase 2, each leaf runs `cadical -q --lrat=true --binary=true` (no `-t`) $\to$ `cake_lpr_safe` (`rc == 0` and `"s VERIFIED UNSAT"`) $\to$ `xz -1` to `/tmp/D6SAT/lrat_xz/<leaf_id>.lrat.xz` $\to$ `sha256sum` recorded in `lean_lrat_xz_sha256.txt` $\to$ `rm -f /tmp/D6SAT/lrat/<leaf_id>.lrat`. At most **one** uncompressed `.lrat` file exists on `/tmp` at any instant (`≤ 15 MB`), keeping persistent `/tmp/D6SAT/` under `~300 MB` (`< 0.3%` of `117 GiB` free).
3. **Resume-safe atomic caching & `SAT_STOP` guard:** Identical to [`d5_harness.py`](file:///workspace/research/STRC6/d5_batch/d5_harness.py): atomic `.tmp → os.replace` JSON cache updates after every leaf, append-only `/tmp/D6SAT/results.jsonl` mirrored by `manifests/results.jsonl.sha256`, and immediate `SAT_STOP` + brute-force `verify_witness` dump if any `T = 21` leaf ever returns SAT.

---

## (5) Sharded Lean Module Architecture: Designing Every Module Down to `≤ ~1,000 MB` RSS

### 5.1 Why `EmitC6_D5` / `SoundnessC6_D5` Hit `~1.95 GB` in PR #152 — And How We Design It Down

Ground-truth binary/kernel analysis in [`STRC6/LEAN_LOWMEM.md`](file:///workspace/research/STRC6/LEAN_LOWMEM.md) plus our source audit of PR #152 ([`CNFC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/CNFC6_D5.lean), [`v2_B4/l149/CNF.lean`](file:///workspace/research/STRC6/v2_B4/l149/CNF.lean)) pinpoint **two distinct causes** of the `1.90–1.95 GB` peak `VmRSS` estimated in `ROUTES.md`:

1. **Avoidable Mathlib Pollution in Pure-Combinatorial CNF/Cut/Emit Modules:**
   - In PR #152, [`CNFC6_D5.lean:15`](file:///workspace/research/STRC6/d5_batch/CNFC6_D5.lean#L15) had an **unused `import ProfileSortD5`** (zero symbols from `ProfileSortD5` were referenced in the file!), and [`v2_B4/l149/CNF.lean:22`](file:///workspace/research/STRC6/v2_B4/l149/CNF.lean#L22) imported `Mathlib.Tactic.Ring` (`1,764 MiB` legacy mapped!) solely for four 1-line `Nat` equalities trivially provable via `omega`/`Nat.succ_mul` in pure `Init`.
   - Consequently, `CNFC6_D5`, all 6 `CutsD5_r*` files, and `EmitC6_D5` mapped **`2,126 MiB` of Mathlib + `SimpleGraph` `.olean*`/`.ir` files** solely to construct and print `List (List ℤ)`!
2. **Legacy Non-`module` `.olean.private` Page-Cache Floor on Mathlib-Importing Modules:**
   - Across all legacy (non-`module`) Lean `v4.33.1` builds importing even `Mathlib.Combinatorics.SimpleGraph.Basic`, Lean maps all 5 file parts (`.olean`, `.olean.private`, `.olean.server`, `.ir.sig`, `.ir`) totaling `1,793–2,126 MiB`. Of the resulting `~1.92 GB` `VmRSS`, **`78%–88%` (`~1.50–1.70 GiB`) is clean reclaimable `RssFile`** and only **`~140–350 MB` is non-reclaimable `RssAnon`** (confirmed live in [`STRC6/run_low_lean.log`](file:///workspace/research/STRC6/run_low_lean.log): `LD7` modules ran at `peak_anon_shmem = 139–317 MB` under `run_low_lean_candidate_v3.sh 600`).
   - **Crucial consequence:** Sharding modules alone in *legacy* non-`module` mode **cannot** reduce total `VmRSS` of a Mathlib-importing file (`SoundnessC6_D6`, `BridgeD6`, etc.) below `~1.75 GB`. To bring **BOTH total `VmRSS ≤ ~1,000 MB` AND `RssAnon ≤ ~280 MB`** on every single module, we combine **three architectural levers**:

#### Three-Lever Design-Down Plan
1. **Lever 1 — Pure `Init` (Zero Mathlib!) for ALL CNF, Cut, Leaf-Data, and Emit Modules (`VmRSS ≤ 280–480 MB`):**
   - `CNFSemantics_D6`, `CNFCore_D6`, all **10 sharded `CutsD6_*` modules**, `LeavesD6_Data`, `EmitCore_D6`, and all **10 tiny sharded emitters `EmitC6_D6_<shard>`** import **ONLY Lean `Init`** (zero Mathlib!).
   - Pure `Init` maps only `370.8 MiB` legacy (`VmRSS ≤ 480 MB`) and **`106.8 MiB` under `module`+`--setup` (`VmRSS ≤ 280 MB`, `RssAnon ≤ 160 MB`)** — cutting `EmitC6_D6` from **`1,950 MB` $\to$ `≤ 280–450 MB` (`4.3×–7×` reduction)**!
2. **Lever 2 — Lean `v4.33.1` `module` + `public import` + `--setup` JSON (Omitting `.olean.private`/`.olean.server`) for ALL Mathlib Modules (`VmRSS ≤ 720–950 MB`):**
   - Per [`LEAN_LOWMEM.md` §3 Rank 2](file:///workspace/research/STRC6/LEAN_LOWMEM.md#L158-L172), `3,996 / 4,009` pinned Mathlib `v4.33.1` modules already support `module`. Passing `--setup=/tmp/D6SAT/setup/<Mod>.json` (generated by a ~30-line Python script populating `importArts` with `[[olean], [irSig, ir]]` and omitting `oleanPrivate`/`oleanServer`) cuts mapped disk `3.1×`:
     - `SimpleGraph.Basic` + `Sym2` + `Finset.Card` (`Core/*`, `BoundsD6`, `OPathFreeD6_*`, `Swap01D6`, `ProfileSortD6_*`, `BridgeD6_*`, `LeavesD6_Cov`, `HairyK5_D6`, `SoundnessC6_D6_Core`): **`577.1 MiB` mapped disk** $\implies$ **`~700–880 MB` total `VmRSS`**, **`~150–250 MB` `RssAnon`**!
     - Thin final `SoundnessC6_D6_Mathlib` (`+ LineGraph`, `Metric`, `Walk.IsCycle`): **`669.9 MiB` mapped disk** $\implies$ **`~780–940 MB` total `VmRSS`**, **`~140–210 MB` `RssAnon`**!
   - Because Lean `v4.33.1` (`Environment.lean:2119`) forbids a `module` file from importing a legacy non-`module` local `.olean`, we place a clean, minimal `module`-native port of only the required `l149`/`C6` reduction + `SortedWitness` definitions inside `STRC6/d6sat/lean/Core/` (`5` small modules `≤ 450` LOC each), leaving frozen `v2_B4/` and `d5_lemmas/` 100% untouched!
3. **Lever 3 — Strict Sharding & Module Size Cap (`≤ 450` LOC, `≤ 55` leaves / `≤ 450` cuts per shard, `.olean` on `/tmp/D6SAT/olean/` ONLY):**
   - Every proof module is kept `≤ 450` LOC (`≤ 1.5 MiB` `.olean`), capping per-module elaboration `RssAnon` to `+40..+120 MB` (avoiding the `+280..+300 MB` spikes of PR #152's 1,408-LOC `OPathFreeD5` and 894-LOC `ProfileSortD5`).
   - All 392 leaves are sharded into **10 balanced cut modules** (`r6`, `r7_unsplit`, `r7_12_16`, `r7_17_21`, `r8_8_14`, `r8_15_19`, `r8_20_24`, `r8_25_30`, `r9`, `r10_12`), each with its own 15-line `EmitC6_D6_<shard>.lean` importing **only** `EmitCore_D6` + that one shard (`≤ 60` leaves loaded per emit invocation!).
   - Build flags: `lean -j1 -M 1400 -s 65536 -DElab.async=false --setup=...` executed via `run_low_lean_candidate_v3.sh 600` (`MIMALLOC_PURGE_DELAY=0`, `MIMALLOC_ARENA_RESERVE=65536`, `oom_score_adj=1000`, `RssAnon` cap `750 MB`).

> **Explicit Feasibility Caveat (What Is Needed If `module`+`--setup` Hits Toolchain Friction):**
> - **Guaranteed `≤ 500 MB` total `VmRSS` unconditionally** (even in legacy non-`module` mode): all **24 pure-`Init` modules** (`CNFSemantics_D6`, `CNFCore_D6`, `CutsD6_*` × 10, `LeavesD6_Data`, `EmitCore_D6`, `EmitC6_D6_*` × 10).
> - **Strictly requires `module` + `--setup` (Step 0 live calibration required):** keeping **total `VmRSS ≤ 1,000 MB`** on the 16 Mathlib-importing modules (`Core/*` through `SoundnessC6_D6_Mathlib`). Step 0 of the future build session must run a 10-second live compile of a 5-line `module` + `--setup` probe importing `SimpleGraph.Basic` + `LineGraph` while recording `/proc/<pid>/smaps_rollup` (`VmRSS`, `RssAnon`, `RssFile`). If an unexpected Lean `v4.33.1` `--setup` meta-IR quirk prevents `module` mode on Mathlib tactics, then total `VmRSS ≤ 1,000 MB` on Mathlib modules is **impossible in legacy non-`module` Lean** (`~1.75–2.0 GB` clean `.olean.private` `RssFile` floor), and the clean fallback is **Legacy-Import Mode**: drop `Core/` (`-1,980` LOC), import frozen `v2_B4/` + `d5_lemmas/{OPathFreeD5,Swap01D5}` directly, keep all 24 CNF/Cuts/Emit modules pure-`Init` (`VmRSS ≤ 480 MB`), and gate the remaining 11 Mathlib modules on **`RssAnon ≤ 350 MB`** via `run_low_lean_candidate_v3.sh 600` (identical to verified `LD8` and `LD7`).

### 5.2 Complete Lean Module List (`STRC6/d6sat/lean/D6SAT/`, `.olean` strictly under `/tmp/D6SAT/olean/`)

| # | Module (`D6SAT.*`) | Import Tier | Scope & Key Exports | Est. LOC | Est. `RssAnon` | Est. Total `VmRSS` (`module`+`--setup`) |
|---:|---|---|---|---:|---:|---:|
| **A. Pure-`Init` CNF, Sharded Cuts, Leaf Data, and Sharded Emitters (Zero Mathlib!)** | | | | | | |
| 1 | `CNFSemantics_D6` | **`Init` only** | `Lit`, `Clause`, `CNF`, `evalLit/Clause/CNF`, `ValidLit/CNF`, `atMostSeq`, `atLeastSeq`, `lexGeEnc`, `chainBlocks` + iff proofs (pure `Init`, zero `Mathlib.Tactic.Ring`) | ~420 | ~130 MB | **`~240 MB`** *(legacy `~420 MB`)* |
| 2 | `CNFCore_D6` | **`Init` only** | `eVar`, `cVar`, `baseTop`, `cpairs`, `coreClauses`, `cnfGen`, `C6Tuple`, `validC6Tuple`, `c6CutClauses`, `profileUnitClausesD6`, `b1ZeroClausesD6`, `s11BridgeClausesD6` (4-case clean), `profAnchorC6TuplesD6` (`not2a` + sel-`T2m`), `LeafModeD6`, `LeafD6`, `cnfD6Gen`, `cnfD6`, `cnfD6NumVars`, `cnfD6_valid` | ~380 | ~150 MB | **`~260 MB`** *(legacy `~440 MB`)* |
| 3–12 | `CutsD6_{r6, r7u, r7a, r7b, r8a, r8b, r8c, r8d, r9, r10_12}` **(10 shards)** | **`Init` only** | Auto-generated `drat-trim` pruned `extraCuts` (`≤ 60` leaves / `≤ 450` cuts per shard) + `leavesD6_<shard>` + `_length : rfl` | ~40–220 each (`~1,200` tot) | ~110–170 MB | **`~220–290 MB`** *(legacy `~400–470 MB`)* |
| 13 | `LeavesD6_Data` | **`Init` only** | Concatenates all 10 shards into `leavesD6List` (`length = 392`), `leavesD6List_valid_params`, `cnfD6List_valid`, `leafMatchesTuple`, per-shard `rfl` key-coverage booleans, pairwise distinct `leafIdD6` | ~260 | ~160 MB | **`~280 MB`** *(legacy `~460 MB`)* |
| 14 | `EmitCore_D6` | **`Init` only** | `leafIdD6`, `clauseToLineD6`, `writeDIMACSStream`, `emitShardD6` (streaming `IO.FS.Handle.putStrLn` directly on `cnfD6Gen p 6 21`) | ~70 | ~110 MB | **`~210 MB`** *(legacy `~380 MB`)* |
| 15–24 | `EmitC6_D6_<shard>` **(10 tiny emitters)** | **`Init` only** | Each 15-line file imports ONLY `EmitCore_D6` + one `CutsD6_<shard>` and runs `#eval emitShardD6 leavesD6_<shard>` to `/tmp/D6SAT/cnf_lean/` (`≤ 60` leaves/run!) | ~15 each (`~150` tot) | ~130–200 MB | **`~240–320 MB`** *(legacy `~400–480 MB`)* |
| **B. Self-Contained `module`-Native `Core/` Base (Eliminated if Falling Back to Legacy Imports)** | | | | | | |
| 25 | `Core.Reduction` | `Mathlib-Basic` | `module`-native `MaxDegreeLe`, `StrongAdj`, `IsStrongClique`, `C6Free`, `ReducedWitness`, `strong_clique_reduction_c6` | ~420 | ~210 MB | **`~810 MB`** |
| 26 | `Core.Budget` | `Mathlib-Basic` | `S_set`, `O_set`, `k11_count`, `reduced_defect_inequality`, `reduced_min_degree`, `reduced_regular_at_two_delta`, `lemma3_master_budget`, `lemma4_b_all_eq`, `lemma4_O_bound` | ~420 | ~220 MB | **`~830 MB`** |
| 27 | `Core.SortedWitness` | `Mathlib-Basic` | `SortedWitness`, `baseAssign`, `sorted_witness_sat_cnfGen_base` (connecting `Core.Reduction` to pure-`Init` `CNFCore_D6`) | ~440 | ~240 MB | **`~860 MB`** |
| 28 | `Core.OPathFree` | `Mathlib-Basic` | Generic `(e1)`: `c6free_O_edge_dichotomy`, `c6free_O_P3_unique_nbr`, `no_P3_in_O_of_c6Free`, `c6free_deg_O_le_one` (`Δ + 3 ≤ r₀`) | ~420 | ~240 MB | **`~860 MB`** |
| 29 | `Core.Swap01` | `Mathlib-Basic` | Generic `(a1)`: `swap01Witness`, `orientAnchorDeg`, `orientAnchorDeg_spec` (preserving `n', r₀, k11, C6Free`) | ~280 | ~200 MB | **`~800 MB`** |
| **C. New $\Delta = 6, T = 21$ Reduction, Pruning, Sorting, Bridge, Sharpness & Soundness Modules** | | | | | | |
| 30 | `BoundsD6` | `Mathlib-Basic` | `casesD6` (151 cells), `mem_casesD6_iff`, `lemma4_bounds_6_21` | ~210 | ~210 MB | **`~810 MB`** |
| 31 | `E2Helpers_D6` | `Mathlib-Basic` | Lemma `(e2-i)` (`t2m_common_nbr_dichotomy`), Lemma `(e2-ii)` (`s11_nbr_trichotomy`), two-anchor mixed-vertex disjointness, `O_match` disjointness & `|O_match| ≤ 2` (`2×2` matching $\to C_6$) | ~360 | ~230 MB | **`~840 MB`** |
| 32 | `E2Bounds_D6` | `Mathlib-Basic` | `(e2)` for `r0 ∈ {10, 11, 12}` + `(e2-r9)` exact per-profile bounds `(5,4,3,2,1,0)` + `casesD6C6` (73 cells) + `mem_casesD6C6_iff` | ~380 | ~240 MB | **`~860 MB`** |
| 33 | `ProfileSortD6_Stage1` | `Mathlib-Basic` | `profiles6` (`9,12,9,6,4,2,1`), `mem_profiles6_iff`, `ProfileStage1Witness`, `sort_stage1_inv` (`SB1`) | ~380 | ~240 MB | **`~860 MB`** |
| 34 | `ProfileSortD6_Stage3` | `Mathlib-Basic` | `ProfileSortedWitness`, `sort_stage3_inv` (`SB2`), `c6free_d6_reduce_and_sort_unordered` (73 cells + `(e2)/(e2-r9)` profile bounds + `C6Free`) | ~360 | ~240 MB | **`~860 MB`** |
| 35 | `BridgeD6_Clauses` | `Mathlib-Basic` | `c6CutClausesD6_sound`, `profileUnitClausesD6_sound`, `b1ZeroClausesD6_sound`, `s11BridgeClausesD6_sound` (all 4 disjoint cases) | ~320 | ~220 MB | **`~830 MB`** |
| 36 | `BridgeD6_Main` | `Mathlib-Basic` | `lightBaseCNF_sound`, `r12LightBaseCNF_sound`, `LeafCompat`, `cnfD6_sat_of_sorted` | ~220 | ~210 MB | **`~810 MB`** |
| 37 | `LeavesD6_Cov` | `Mathlib-Basic` | Imports `LeavesD6_Data` + `BridgeD6_Main` + `ProfileSortD6_Stage3`; proves `leavesD6List_covered` (uses pure-`Init` `rfl` tables!) | ~180 | ~200 MB | **`~800 MB`** |
| 38 | `HairyK5_D6_Core` | `Mathlib-Basic` | 15-vertex $H_{3,6}$ (`Fin 15`), `hairyK5D6Edges_card = 20`, `maxDegree ≤ 6`, `IsStrongClique`, `C6Free` (core-5 pigeonhole) | ~160 | ~200 MB | **`~800 MB`** |
| 39 | `SoundnessC6_D6_Core` | `Mathlib-Basic` | `c6free_6_21_implies_cases_sat`, `c6free_strong_clique_bound_deg6_conditional` (`hUNSAT → C.card ≤ 20`), `#print axioms` | ~90 | ~180 MB | **`~780 MB`** |
| 40 | `SoundnessC6_D6_Mathlib` | **`Mathlib-Full`** (`+ LineGraph, Metric, Walks`) | Thin final Mathlib adapter (`strongAdj_of_lineGraph_edist_le_two`, `c6Free_of_no_isCycle6`, `c6free_strong_clique_bound_deg6_mathlib`, `hairyK5_d6_sharpness`, `#print axioms`) | ~110 | ~190 MB | **`~880–940 MB`** |
| **Total** | **40 small modules** *(24 pure-`Init` + 16 Mathlib)* | — | **Zero edits to `v2_B4`/`d5_lemmas`/`ld*`/`cckp43`** | **`~7,230` LOC** *(or `~5,250` w/o `Core/`)* | **Peak `≤ 260 MB`** | **Peak `≤ 940 MB` (`≤ 1,000 MB`!)** |

*(Breakdown: Group A = `~2,480` LOC including `~1,200` auto-generated `CutsD6_*` tuple tables + `~1,280` pure-`Init` CNF/Data/Emit code; Group B `Core/` = `~1,980` LOC of mechanical `module`-annotated ports of existing audited `l149`/`C6` files; Group C = `~2,770` LOC of $\Delta = 6$ proof/bridge/sharpness/soundness modules. In Legacy-Import Fallback mode, Group B is dropped and `CNFSemantics_D6` can be trimmed, reducing hand-written code to `~2,500–3,200` LOC.)*

---

## (6) Executed PySAT-Only 10-Leaf Pilot (`/tmp/d6plan/`, NO LRAT, NO `cake_lpr`)

Executed strictly under the planning envelope:
```bash
nice -n 19 timeout 300 bash -c 'ulimit -v 1500000; python3 -B /tmp/d6plan/pilot_10leaves.py'
```
- **Scripts & Logs (strictly on `/tmp/d6plan/`):** `/tmp/d6plan/verify_math.py`, `/tmp/d6plan/pilot_10leaves.py`, `/tmp/d6plan/check_selective_t2m.py`, `/tmp/d6plan/check_r6_r7_hotspots.py`, and `/tmp/d6plan/pilot_results.json`.
- **Solver & Resource Footprint:** PySAT `cadical195` only (zero LRAT, zero `cake_lpr`, zero Lean builds); entire 10-leaf pilot + 15 extra checks + 4 $\Delta = 5$ calibrations completed in **`~7 s` wall** with **`50.82 MB` peak process RSS**.

### 6.1 Measured Results on All 10 Pilot Leaves (`P1..P10` from `d67/ROUTES.md` §2.2 Phase II)

| Pilot ID | Leaf Spec (`D = 6`, `not2a + T2m + S11`) | Vars / Base Cl | Status | CEGAR Iters | Raw Cuts | Conflicts | Decisions | Wall (s) | Verification / Reading |
|---|---|---:|:---:|---:|---:|---:|---:|---:|---|
| **`P1_CTRL`** | `(15, 7)(0,5,0) T = 20` (`light`) | `3,114 / 9,107` | **`SAT`** | 10 | 422 | 534 | 5,414 | **`0.028 s`** | **`witness_ok=True`**: `\|V\|=15, \|E\|=21, \|C\|=20, max_deg=6, min_r0=7, prof=(0,5,0), C6-free=True, strong_ok=True` (hairy $K_5$ + 1 non-clique pendant-pendant edge) |
| **`P2`** | `(15, 6)` unsplit `T = 21` | `2,829 / 7,807` | **`UNSAT`** | 20 | 950 | 9,953 | 25,691 | **`0.223 s`** | Peak `r0 = 6` cut leaf (`8.2×` fewer conflicts than D5's `(16,9)`) |
| **`P3`** | `(16, 7)(0,5,0) T = 21` (`light`) | `3,580 / 10,832` | **`UNSAT`** | 17 | 800 | 13,780 | 27,324 | **`0.318 s`** | Peak `r0 = 7` split cut leaf |
| **`P4`** | `(18, 7)(0,5,0) T = 21` (`light`) | `4,412 / 14,366` | **`UNSAT`** | 13 | 600 | 10,491 | 34,243 | **`0.288 s`** | Mid-high `r0 = 7` split leaf |
| **`P5`** | `(20, 7)(0,5,0) T = 21` (`light`) | `5,316 / 18,420` | **`UNSAT`** | 1 | 0 | 12,789 | 20,948 | **`0.375 s`** | High-`n` `r0 = 7` phase transition (`0` cuts) |
| **`P6`** | `(16, 8)(0,5,1) T = 21` (`light`) | `4,047 / 13,223` | **`UNSAT`** | 14 | 650 | 15,840 | 32,220 | **`0.370 s`** | Peak `r0 = 8` cut leaf (`5.2×` fewer conflicts than D5's `(16,9)`) |
| **`P7`** | `(18, 8)(0,5,1) T = 21` (`light`) | `4,981 / 17,711` | **`UNSAT`** | 12 | 550 | 14,575 | 36,004 | **`0.380 s`** | Mid `r0 = 8` leaf |
| **`P8`** | `(19, 8)(0,5,1) T = 21` (`light`) | `5,478 / 20,222` | **`UNSAT`** | 1 | 0 | 15,681 | 25,391 | **`0.443 s`** | Hardest `0`-cut `r0 = 8` pilot leaf |
| **`P9`** | `(30, 8)(0,5,1) T = 21` (`light`) | `12,265 / 59,591` | **`UNSAT`** | 1 | 0 | **581** | 1,269 | **`0.079 s`** | Max-`n` `r0 = 8` (`useT2m=false` drops to `41,111` cl / `678` conf / `0.051 s`!) |
| **`P10`** | `(14, 9)(0,4,3) T = 21` (`light`) | `3,491 / 10,960` | **`UNSAT`** | 1 | 0 | 8,374 | 12,566 | **`0.170 s`** | Hardest post-`(e2-r9)` `r0 = 9` leaf (`0` cuts) |

### 6.2 Key Additional Empirical Findings from Bounded `/tmp/d6plan/` Scans

1. **Second Non-Vacuity Control (`E13_CTRL_unspl`, `(15, 7) T = 20` unsplit):** Returned **`SAT`** in `0.560 s` (`witness_ok=True`), recovering **exact hairy $K_5$** (`|V| = 15, |E| = |C| = 20`, exact degree sequence `[1,1,1,1,1,1,1,1,1,1, 6,6,6,6,6]`, `min_r0_over_C = 7`, `C6-free = True`). *(Note: decoding must filter `c_var(n, u, v)` strictly to `cpairs(n, r0)` (`u < r0`), since `c_var` on pairs inside $O \times O$ are unused free variables in `cnfGen`.)*
2. **Hidden `r0 = 7` Unsplit Hotspot Caught & Eliminated (`/tmp/d6plan/check_r6_r7_hotspots.py`):**
   - All 16/16 `r0 = 6` unsplit cells (`n = 7..22`) solved UNSAT in `≤ 0.268 s` and `≤ 12,772` conflicts (`(14, 6)` peak).
   - In `r0 = 7` unsplit, `n = 12, 13, 21` spiked to **`38,955`**, **`58,778`**, and **`23,332` conflicts** (`0.78 s`, `1.34 s`, `0.58 s`). Splitting `r0 = 7` across `n = 12..21` (`Stage 3b+`, 392 leaves) slashed them to `≤ 6,838`, `≤ 11,756`, and `≤ 8,064` conflicts (`0.11–0.27 s`)!
3. **Full `r0 = 8, (0, 5, 1)` Bell Curve (`n = 12..24`):** All 13 cells solved UNSAT cleanly with a smooth single peak of **`16,585` conflicts (`0.427 s`)** at `(15, 8)(0, 5, 1)` — **`5.0×` fewer conflicts than $\Delta = 5$'s `(16, 9)` (`82,087` conflicts)**.
4. **Selective `T2m` Validation (`useT2m := (k11 == 0 ∧ n ≤ 24)`):** On `(30, 8)(4, 1, 1)` (the worst-case clause count under always-on `T2m`), disabling `T2m` cut clauses from **`89,041 → 52,081` (`-42%`)** while keeping the exact same **`79` conflicts (`0.041 s`)**; on `(20, 7)(5, 0, 0)`, clauses dropped `28,090 → 18,730` at the exact same **`82` conflicts (`0.015 s`)**.
5. **Combinatorial Verification of `(e2)`, `(e2-r9)`, Clean 4-Case `S11`, and `CCKP43` `n' ≤ 24` Cap (`/tmp/d6plan/verify_math.py`):** Confirmed `43/43` profiles exact match (0 duplicates) for clean 4-case `S11`, exact tightness `(5, 4, 3, 2, 1, 0)` at `r0 = 9` and `(2, 2, 2, 0; 2, 2; 1)` at `r0 = 10..12` with `2_match = False` everywhere, and `max |V(H)| ≤ 24` across all `1,024` labeled 5-vertex $G[U]$ under `CCKP43` + Tutte–Berge + Step 5.

---

## (7) Risks, Pre-Execution Gates, and Explicit Fallbacks

### 7.1 Concrete Risk Register & Mitigations

| # | Risk | Likelihood | Severity | Quantitative Trigger | Exact Fallback / Mitigation |
|---|---|---:|---:|---|---|
| **R1** | **Unprobed `r0 = 7` or `r0 = 8` leaf exceeds `800 MB` `cake_lpr` RSS** (despite `≤ 16.6k` conflicts across all tested leaves) | Low (`10–15%`) | High | Phase 0 LRAT pilot OR Phase 2 sees ANY leaf `> 700 MB` `cake_lpr` RSS or `> 12 MB` raw LRAT | **Fallback F1 (Selective Depth-2/3 `CubeTree` C&C):** Add `~150` LOC `CubeTree.covers` branching on 2–3 high-degree `e(s, o)` variables strictly on the offending leaf(s), splitting into `4–8` sub-leaves each guaranteed `< 400 MB` `cake_lpr` RSS. |
| **R2** | **Large-`n` `r0 = 8` tail (`n = 25..30`, `52k` cl) causes `cake_lpr` RSS `> 700 MB` from input-clause table size** | Low (`10%`) | Medium | Phase 0 job `P9 (30, 8)(0,5,1)` or `(30, 8)(4,1,1)` exceeds `700 MB` `cake_lpr` RSS | **Fallback F2 (Stage 4 `n' ≤ 24` Cap):** Enable our verified `CCKP43` + Tutte–Berge + Step 5 `n' ≤ 24` bound (`/tmp/d6plan/verify_math.py` §4, `+~350` Lean LOC), lopping off all `56` leaves at `n = 25..30` and capping max CNF at `8,263 vars / 35,447 cl`. |
| **R3** | **Lean `v4.33.1` `module` + `--setup` hits a meta-IR/tactic edge case on Mathlib imports** (preventing total `VmRSS ≤ 1,000 MB` on Mathlib modules) | Medium (`20–30%`) | Medium | Step 0 live 10-second `module`+`--setup` calibration fails to elaborate `SimpleGraph.Basic + LineGraph` or exceeds `1,050 MB` `VmRSS` | **Fallback F3 (Legacy-Import + `leancap` `RssAnon` Gate):** Drop `Core/` (`-1,980` LOC), import frozen `v2_B4/` + `d5_lemmas/{OPathFreeD5,Swap01D5}` directly, keep all 24 pure-`Init` `CNFCore`/`Cuts`/`Leaves_Data`/`Emit` modules at **`VmRSS ≤ 480 MB`**, and compile the remaining 11 Mathlib modules under `run_low_lean_candidate_v3.sh 600` (enforcing **`RssAnon ≤ 350 MB`**, `cap 750 MB`, identical to verified `LD8`/`LD7`). *Note: if a hard `VmRSS ≤ 1,000 MB` rule were required even on legacy Mathlib imports without `module`+`--setup`, that is mathematically impossible (`~1.75 GB` clean `.olean.private` page-cache floor) and requires either accepting `RssAnon` gating or fixing the `--setup` meta-IR map.* |
| **R4** | **Host `virtio_balloon` re-inflation (`MemAvailable` drops to `~2.7 GB`) or `W = 29` resumes mid-batch** | Medium (`25%`) | Medium | `MemAvailable < 1,000 MB` (`LEAN_LOWAVAIL_KILL`, `rc = 75`) or `W = 29` exits `T` state | **Automatic Yield + Atomic Resume:** Both `run_low_d5.sh` and `run_low_lean_candidate_v3.sh` yield automatically (`rc = 75`), `cadical` runs without `-t` (SIGSTOP-safe), and all Python phase runners persist atomic per-leaf checkpoints under `/tmp/D6SAT/` so runs resume with zero lost work. |
| **R5** | **Residual CEGAR cut bloat on a single `CutsD6_<shard>` module** (causing Lean compile RSS or `.olean` bloat) | Low (`10%`) | Low | Any shard exceeds `500` core cuts or `300` LOC | **Sub-shard automatically:** Split that band shard by `n` (e.g., `CutsD6_r8b1`, `CutsD6_r8b2`) and emit a matching 15-line `EmitC6_D6_*` file; pure-`Init` cut shards remain `< 300 MB` `VmRSS`. |
| **R6** | **Lean-vs-Python DIMACS drift** (subtle ordering bug in `T2m` or clean 4-case `S11`) | Low (`10%`) | High (caught early) | Any SHA-256 mismatch in Phase 1D parity check | **Zero-drift gate:** Phase 1D requires `392/392` exact SHA-256 byte-identity + `audit_dimacs_file` BEFORE Phase 2 starts; Phase 0 tests 5 tiny/pilot CNFs first (matching `EmitC6_P0`). |
| **R7** | **Unexpected `SAT` on a `T = 21` leaf** (either an encoding bug or a genuine $C_6$-free counterexample!) | Very Low (`< 1%`) | Critical | Any `T = 21` leaf returns `SAT` with `0` $C_6$ cycles | **Immediate `SAT_STOP`:** Halt batch immediately, dump graph to `/tmp/D6SAT/SAT_STOP.json` + `STRC6/d6sat/SAT_STOP.md`, run independent brute-force `verify_witness` (checking `cpairs` filtering, `maxDeg ≤ 6`, `|C| ≥ 21`, strong adjacency, full DFS $C_6$-freeness), and investigate before any further run. |

### 7.2 Mandatory Pre-Commit Go/No-Go Gates (Next Execution Session)

Before writing the full 40-module Lean codebase or launching the 392-leaf batch, execute two `< 5 min` gates strictly on `/tmp`:
1. **Gate 0A — 10-Second Lean `module` + `--setup` Calibration:** Compile one 5-line `module` file importing `Mathlib.Combinatorics.SimpleGraph.Basic` + `LineGraph` + `Metric` using `--setup=/tmp/D6PILOT/setup.json` (omitting `.olean.private`/`.olean.server`) via `run_low_lean_candidate_v3.sh 600` while logging `/proc/<pid>/smaps_rollup` (`VmRSS`, `RssAnon`, `RssFile`).
   - **PASS (`VmRSS ≤ 1,000 MB`):** Proceed with Option 1 (`D6SAT` self-contained `module`+`--setup` package).
   - **FAIL:** Activate Fallback F3 (pure-`Init` `CNFCore`/`Cuts`/`Emit` at `VmRSS ≤ 480 MB` + legacy-import Mathlib modules gated on `RssAnon ≤ 350 MB`).
2. **Gate 0B — 10-Leaf LRAT + `cake_lpr_safe` Pilot (`/tmp/D6PILOT/`, `< 3 min`, 1 job at a time via `run_low_d5.sh 1200`):** Run CEGAR $\to$ `drat-trim` $\to$ `cadical -q --lrat=true --binary=true` $\to$ `cake_lpr_safe` on `P1..P10` plus `(30, 8)(4, 1, 1)` (`useT2m=false`) and `(15, 8)(0, 5, 1)` (overall peak conflict leaf).
   - **GO:** `P1` recovers brute-force-verified `T = 20` witness, ALL 11 real `T = 21` leaves return `s VERIFIED UNSAT` with `cake_lpr` RSS `≤ 700 MB` (hard limit `800 MB`) and raw LRAT `≤ 12 MB`.
   - **TRIGGER F1/F2:** If 1–3 mid-band leaves breach `700 MB`, enable Fallback F1 (`CubeTree` C&C); if `n = 30` breaches `700 MB`, enable Fallback F2 (Stage 4 `n' ≤ 24` cap).

Status: READY
