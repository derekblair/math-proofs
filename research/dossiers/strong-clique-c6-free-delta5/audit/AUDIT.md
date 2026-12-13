# Independent End-to-End Audit: $\Delta = 5$ ($T = 16$) $C_6$-Free Strong Clique Batch (`STRC6/d5_batch/`)

- **Date:** 2026-11-28 (PST)
- **Auditor Role:** Fresh, Independent Auditor (strictly read-only on `STRC6/` and `/tmp/D5BATCH/` except writing this deliverable `AUDIT.md` + `AUDIT.md.sha256`; all scratch isolated under `/tmp/D5AUDIT/` and removed upon completion; every Lean, CaDiCaL, and `cake_lpr_safe` invocation executed strictly sequentially via [`run_low_d5.sh`](file:///workspace/research/STRC6/run_low_d5.sh)).
- **Audited Target:** [`STRC6/d5_batch/`](file:///workspace/research/STRC6/d5_batch/) (builder report: [`BATCH_REPORT.md`](file:///workspace/research/STRC6/d5_batch/BATCH_REPORT.md), manifests: [`d5_batch/manifests/`](file:///workspace/research/STRC6/d5_batch/manifests/), off-workspace proof artifacts: `/tmp/D5BATCH/{cnf_lean,lrat_xz}/`).
- **Scope:** All **59 open `(n, r0)` cells** of `casesD5C6` decomposed into **180 leaves** (`leavesD5List`), claiming $\omega_S(G) \le 15$ for all finite simple $C_6$-free graphs with $\Delta(G) \le 5$, together with the sharp witness `hairyK5` attaining $\omega_S = 15$. Every builder claim — including the builder's own Phase 3 re-encode — was treated as unverified and independently audited from scratch.

---

## Executive Summary: Per-Item Audit Status

| Audit Item | Summary of Independent Finding | Status |
|---|---|---|
| **1. Integrity & 59-Cell Inventory** | `INPUT_HASHES.sha256` (`33/33 OK`), `D5_NEXT_PLAN.md.sha256` (`OK`), `d5_lemmas/{HASHES,PLAN.md,VERIFY.md}.sha256` (`11/11 OK`), `v2_B4/HASHES.md` (`27/27 OK`), `manifests/*.sha256` (`50/50 + 3/3 OK` pre-audit), `/tmp/D5BATCH/cnf_lean` (`180/180 OK`), `/tmp/D5BATCH/lrat_xz` (`180/180 OK`), `cake_lpr.sha256` (`4/4 OK`). Independent Python recomputation of `casesD5C6` (`59` cells) and `profiles5` yields exact 1-to-1 match with all `180` leaves. | **VERIFIED** |
| **2(a). Conditional Lean Statements & External UNSAT Boundary** | Exact assumptions and conclusions of `c6free_strong_clique_bound_deg5_conditional` and `c6free_strong_clique_bound_deg5_mathlib` audited line-by-line and kernel type-checked. The conditional hypothesis `hUNSAT` is **exact** ("each of the 180 Lean `cnfD5` formulas is UNSAT") and is discharged **only** by external emission + `cadical` + `cake_lpr_safe` (plainly documented below). | **VERIFIED** |
| **2(b). Cut Clause Soundness (`CutsD5_r*` + Anchor Cuts)** | **Proved sound inside Lean** (`c6CutClauseD5_sound`, `c6CutClausesD5_sound`, `filter_validC6Tuple_all`, `cnfD5_sat_of_sorted`): every `C6Free` witness satisfies every emitted cut clause; none are assumed. All `2,623/2,623` residual cuts in `CutsD5_r5..r10` pass `validC6Tuple p.n` (0 dropped). | **VERIFIED** |
| **2(c). Lean-to-DIMACS Emitter Fidelity (`EmitC6_D5`)** | `EmitC6_D5.emitLeafD5` directly calls `cnfD5Gen p 5 16` (not a separate re-implementation), printing header `p cnf (cnfD5NumVars p) (cnfD5 p).length` and exact literals matching `evalLit` semantics. `cnfD5List_valid` proves `1 ≤ l.natAbs ≤ cnfD5NumVars p` (no `0` literals, no out-of-range vars). `groupLeavesD5 "all"` is definitionally equal (`rfl`) to `leavesD5List`; all 180 leaf IDs are pairwise distinct. | **VERIFIED** |
| **2(d). Case/Profile Coverage (`leavesD5List_covered`)** | Covers all `59` cells of `casesD5C6` × `profiles5` under the proved `swap01` orientation (`orientAnchorDeg` on `ReducedWitness`, no `hseed_orient` conflict) and the proved `(e1)` exclusion `lemma4_bounds_5_16_c6_tight` (`r₀ = 9 → 1 ≤ k11 → n' ≤ 15`), eliminating only `(16, 9, (1, 3, 3))`. No leaf mode (`unsplit`, `light` with `useT2a = true/false`, `r10Light`) drops any case. | **VERIFIED** |
| **2(e). Final Statement Fidelity & Non-Vacuity** | `c6free_strong_clique_bound_deg5_mathlib` uses pure Mathlib definitions (`SimpleGraph (Fin N)`, `G.maxDegree ≤ 5`, `¬ ∃ u p, p.IsCycle ∧ p.length = 6`, `G.lineGraph.edist ≤ 2`, `C.card ≤ 15`) with zero redefinitions or vacuity; `hairyK5_sharpness` unconditionally proves tightness (`|C| = 15`) inside Lean. | **VERIFIED** |
| **2(f). Zero-Reuse Rebuild, Hygiene & Axioms** | All `25` upstream + batch modules + `AuditCheck` rebuilt from scratch in `/tmp/D5AUDIT/lean/` (zero `.olean` reuse, `STRC6` absent from `LEAN_PATH`, `lean -j1 -M 3000 -s 65536` via `run_low_d5.sh 3000`): `26/26 rc = 0`, `0` warnings, `0` banned tokens (`sorry`/`admit`/`native_decide`/`ofReduceBool`/`implemented_by`/`extern`/`axiom`/`opaque`), all `26` audited theorems have `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`. | **VERIFIED** |
| **3. Certificates (Re-Emit + 180/180 LRAT Replay)** | Rebuilt `EmitC6_D5` re-emitted all `180/180` CNFs into `/tmp/D5AUDIT/cnf/`: `180/180` SHA-256 byte-identical to `manifests/lean_cnf_sha256.txt` and `/tmp/D5BATCH/cnf_lean/`, `180/180` DIMACS-audited (`0` empty clauses). Independently decompressed and re-verified **all `180/180`** `.lrat.xz` proofs against our freshly emitted CNFs via `cake_lpr_safe`: **`180/180 s VERIFIED UNSAT`** (`rc = 0`, peak `cake` RSS `941.04 MB`, `82,716,740` uncompressed LRAT bytes). | **VERIFIED** |
| **4. Truly Independent From-Scratch Cross-Check** | Wrote a completely independent Python encoder (`IndepCNF`: compact clique-first numbering, binary-tree unary merger cardinality, downward-implication suffix SB2, brute-force DFS 6-cycle CEGAR, disk cut audit, brute-force witness verifier; zero shared code with `d5_batch` or `d5_reenc`). Verified **3/3 SAT controls `SAT_VERIFIED`** (including Hairy $K_5$ at $T=15$ with `|C|=15, max_deg=5, C6-free`) and **18/18 real $T=16$ leaves `s VERIFIED UNSAT`** (top 10 hardest + 5 random `seed=20261128` + 3 band reps covering all 6 $r_0$ bands and all 4 modes; `0` SAT at $T=16$). | **VERIFIED** |
| **5. Adversarial Tamper Suite** | All **10/10** tamper mutations (`T1a` base clause flip, `T1b` cut clause flip, `T1c` 1-bit LRAT flip, `T2a` drop leaf with adjusted lengths, `T2b` drop `r10` band, `T3a` strengthen `≤ 15 → ≤ 14`, `T3b` change `T: 16 → 15` in `CNFC6_D5`, `T3c` Lean emit at `T=15` yielding SAT, `T4` insert `sorry`, `T5` inject invalid 6-tuple) were **CAUGHT** as expected. | **VERIFIED** |

---

## Explicit Plain Statement: What IS and IS NOT Proved Inside Lean vs. by External Checkers

To maintain strict epistemic clarity, the boundary between the Lean kernel and external verification is stated plainly:

### What IS Proved Unconditionally Inside the Lean 4 Kernel (`v4.33.1`, axioms `⊆ {propext, Classical.choice, Quot.sound}`)
1. **Reduction & Encoding Soundness (`Erdos149.c6free_5_16_implies_cases_sat`):** For every `N : ℕ`, every finite simple $C_6$-free graph `G : SimpleGraph (Fin N)` with maximum degree `≤ 5` and strong clique `C` of size `≥ 16`, there exists a leaf `p ∈ leavesD5List` (one of the 180 concrete `LeafD5` instances covering all 59 cells of `casesD5C6`) and a truth assignment `σ : ℕ → Bool` such that `evalCNF σ (cnfD5 p) = true`. This includes machine-checked Lean proofs of the $72 \to 59$ $P_3$-free reduction `(e1)`, the `(16, 9, (1, 3, 3))` exclusion, the `swap01` orientation `(a1)`, `SB1`/`SB2` sorting, `lightBaseCNF`/`r10LightBaseCNF` (`profileUnitClausesD5`, min-degree `atLeastSeq`, `b1ZeroClausesD5`), and **every upfront anchor and residual $C_6$ cut clause**.
2. **Conditional Upper Bound (`Erdos149.c6free_strong_clique_bound_deg5_conditional` & `Erdos149.c6free_strong_clique_bound_deg5_mathlib`):** Lean proves the **implication** `hUNSAT → C.card ≤ 15`, where `hUNSAT` is the explicit hypothesis `∀ p ∈ leavesD5List, ∀ σ : ℕ → Bool, evalCNF σ (cnfD5 p) = false`.
3. **DIMACS Literal-Bound Validity (`Erdos149.cnfD5List_valid`):** Lean proves that every literal `l` in every clause of all 180 `cnfD5 p` formulas satisfies `1 ≤ l.natAbs ≤ cnfD5NumVars p`.
4. **Sharpness Lower Bound (`Erdos149.hairyK5_sharpness`):** Lean proves **unconditionally** (zero external dependencies) that the 10-vertex hairy $K_5$ graph satisfies `hairyK5.maxDegree ≤ 5`, has no Mathlib `Walk.IsCycle` of length 6, and has a Mathlib strong clique of exact cardinality `15`.

### What IS NOT Proved Inside Lean (Discharged ONLY by External Checkers)
1. **Unsatisfiability of the 180 CNFs (`hUNSAT`) is NOT proved inside the Lean kernel.** Neither CaDiCaL nor `cake_lpr` is executed inside Lean's kernel, nor are the 180 LRAT proofs checked by an in-Lean kernel reducer (which is infeasible for `82.7 MB` of LRAT proofs under `-M 3000`, and `native_decide` is rightly banned).
2. **`hUNSAT` is discharged ONLY externally** by the following chain:
   - **DIMACS emission:** Running Lean's `#eval runD5Emit` ([`EmitC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/EmitC6_D5.lean)) to write `(cnfD5Gen p 5 16)` for all 180 leaves of `leavesD5List` to DIMACS `.cnf` files (verified 180/180 byte-identical on fresh rebuild, with 0 empty clauses and Lean-proved literal bounds).
   - **Refutation generation (untrusted):** CaDiCaL v2.1.3 (`--lrat=true --binary=true`) generating binary LRAT refutations.
   - **Refutation verification (trusted external checker):** HOL4/CakeML-verified `cake_lpr` (`/workspace/tools/cake_lpr/cake_lpr.bin` via [`cake_lpr_safe`](file:///workspace/tools/cake_lpr/cake_lpr_safe), source/assembly verified against `cake_lpr.sha256`), independently re-executed by this auditor on all `180/180` `(re-emitted .cnf, decompressed .lrat)` pairs and returning `rc = 0` and `"s VERIFIED UNSAT"` on every leaf.

### Complete Trusted Computing Base (TCB) for the Unconditional Mathematical Claim
Any claim of the unconditional theorem *"Every finite simple $C_6$-free graph $G$ with $\Delta(G) \le 5$ satisfies $\omega_S(G) \le 15$, and this bound is sharp ($\omega_S(\text{hairy } K_5) = 15$)"* rests on:
1. Lean `v4.33.1` kernel + standard axioms `[propext, Classical.choice, Quot.sound]` across all 25 source modules (including the 5 minimal audited `L149` derivatives in `v2_B4/l149/`).
2. Lean `#eval` DIMACS serialization (`EmitC6_D5.lean`, `writeDIMACSStream` / `clauseToLineD5`), backed by `cnfD5List_valid` and audited 180/180 byte-identical on fresh emission with 0 empty clauses.
3. HOL4/CakeML-verified `cake_lpr` binary (`cake_lpr.bin`, `cake_lpr.sha256` verified `4/4 OK`) certifying all `180/180` binary LRAT proofs as `s VERIFIED UNSAT`.
4. Corroborated (outside the formal TCB) by our completely independent from-scratch encoder (`IndepCNF`) confirming `3/3` SAT controls and `18/18` hard/random/band-rep $T=16$ leaves `s VERIFIED UNSAT`.

---

## 1. Integrity & Independent 59-Cell Inventory Verification

All checksum checks were executed before running any `run_low_d5.sh` commands:

1. **Read-only baseline [`INPUT_HASHES.sha256`](file:///workspace/research/STRC6/d5_batch/INPUT_HASHES.sha256):** `sha256sum -c` $\to$ **`33 / 33 OK`** (`v2_B4/`, `l149/`, `d5_lemmas/`, `d5_reenc/` completely unmodified).
2. **Plan & verified prerequisite lemmas:**
   - [`D5_NEXT_PLAN.md.sha256`](file:///workspace/research/STRC6/D5_NEXT_PLAN.md.sha256): **`OK`** (`ec76b235f1f5ab06...`).
   - [`d5_lemmas/HASHES.sha256`](file:///workspace/research/STRC6/d5_lemmas/HASHES.sha256): **`9 / 9 OK`**; [`d5_lemmas/PLAN.md.sha256`](file:///workspace/research/STRC6/d5_lemmas/PLAN.md.sha256): **`OK`**; [`d5_lemmas/VERIFY.md.sha256`](file:///workspace/research/STRC6/d5_lemmas/VERIFY.md.sha256): **`OK`**.
   - [`v2_B4/HASHES.md`](file:///workspace/research/STRC6/v2_B4/HASHES.md): **`27 / 27 OK`**.
   - `/workspace/tools/cake_lpr/cake_lpr.sha256`: **`4 / 4 OK`** (`Makefile`, `basis_ffi.c`, `cake_lpr.S`, `cake_lpr_arm8.S`).
3. **Batch manifests & `/tmp/D5BATCH/` files:**
   - [`d5_batch/manifests/d5_batch_artifacts.sha256`](file:///workspace/research/STRC6/d5_batch/manifests/d5_batch_artifacts.sha256): **`50 / 50 OK`** pre-audit (and **`49 / 49 OK`** post-audit on all non-log files; `run_low_d5.log` received audit START/END lines from `run_low_d5.sh`).
   - [`lean_cert_manifest.json.sha256`](file:///workspace/research/STRC6/d5_batch/manifests/lean_cert_manifest.json.sha256), [`reenc_manifest.json.sha256`](file:///workspace/research/STRC6/d5_batch/manifests/reenc_manifest.json.sha256), [`results.jsonl.sha256`](file:///workspace/research/STRC6/d5_batch/manifests/results.jsonl.sha256): **`3 / 3 OK`**.
   - [`lean_cnf_sha256.txt`](file:///workspace/research/STRC6/d5_batch/manifests/lean_cnf_sha256.txt) vs `/tmp/D5BATCH/cnf_lean/`: **`180 / 180 OK`** (exact `180` files, `0` extras).
   - [`lean_lrat_xz_sha256.txt`](file:///workspace/research/STRC6/d5_batch/manifests/lean_lrat_xz_sha256.txt) vs `/tmp/D5BATCH/lrat_xz/`: **`180 / 180 OK`** (exact `180` files, `0` extras).
   - Cross-check of [`lean_cert_manifest.json`](file:///workspace/research/STRC6/d5_batch/manifests/lean_cert_manifest.json) against both SHA-256 manifests: **`180 / 180` exact hash & basename match**.
   - `STRC6/d5_batch/` disk footprint: **`16 MB`** (`< 50 MB` budget), `0` `.cnf`/`.lrat*` files on `/workspace`.
4. **Independent Python recomputation of `casesD5C6` & 180 leaves:**
   - Recomputed directly from [`OPathFreeD5.lean:1307-1320`](file:///workspace/research/STRC6/d5_lemmas/OPathFreeD5.lean#L1307-L1320) (`maxND5C6`, `casesD5C6`) and [`ProfileSortD5.lean:30-34`](file:///workspace/research/STRC6/d5_lemmas/ProfileSortD5.lean#L30-L34) (`profiles5`):
     - `casesD5C6` = **59** unique `(n, r0)` cells: `r0 = 5` (`7..13`, 7 cells), `r0 = 6` (`7..18`, 12 cells), `r0 = 7` (`7..21`, 15 cells), `r0 = 8` (`8..20`, 13 cells), `r0 = 9` (`9..16`, 8 cells), `r0 = 10` (`10, 12, 14, 16`, 4 cells).
     - `profiles5` counts = `{5: 6, 6: 9, 7: 6, 8: 4, 9: 2, 10: 1}`.
     - Expanding `r0 ∈ {5, 6}` unsplit (`7 + 12 = 19`), `r0 = 7` split (`15 × 6 = 90`), `r0 = 8` split (`13 × 4 = 52`), `r0 = 9` split excluding `(16, 9, (1, 3, 3))` (`8 × 2 - 1 = 15`), and `r0 = 10` `r10Light` (`4 × 1 = 4`) gives **`180` leaves** matching the `180` manifest basenames 1-to-1 in exact order.

---

## 2. Lean-to-CNF Bridge Audit & Zero-Reuse From-Scratch Rebuild

### 2.1 Line-by-Line Review of Core Bridge Modules (`2a`–`2e`)

We read [`CNFC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/CNFC6_D5.lean), [`BridgeD5.lean`](file:///workspace/research/STRC6/d5_batch/BridgeD5.lean), [`LeavesD5.lean`](file:///workspace/research/STRC6/d5_batch/LeavesD5.lean), [`CutsD5_r5.lean`](file:///workspace/research/STRC6/d5_batch/CutsD5_r5.lean)–[`CutsD5_r10.lean`](file:///workspace/research/STRC6/d5_batch/CutsD5_r10.lean), [`EmitC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/EmitC6_D5.lean), [`HairyK5.lean`](file:///workspace/research/STRC6/d5_batch/HairyK5.lean), and [`SoundnessC6_D5.lean`](file:///workspace/research/STRC6/d5_batch/SoundnessC6_D5.lean) line by line, together with upstream [`v2_B4/CNFC6.lean`](file:///workspace/research/STRC6/v2_B4/CNFC6.lean), [`v2_B4/ReductionC6.lean`](file:///workspace/research/STRC6/v2_B4/ReductionC6.lean), [`v2_B4/HkBridge.lean`](file:///workspace/research/STRC6/v2_B4/HkBridge.lean), [`v2_B4/l149/CNF.lean`](file:///workspace/research/STRC6/v2_B4/l149/CNF.lean), [`v2_B4/l149/Reduction.lean`](file:///workspace/research/STRC6/v2_B4/l149/Reduction.lean), [`d5_lemmas/OPathFreeD5.lean`](file:///workspace/research/STRC6/d5_lemmas/OPathFreeD5.lean), and [`d5_lemmas/ProfileSortD5.lean`](file:///workspace/research/STRC6/d5_lemmas/ProfileSortD5.lean):

- **2(a) Exact Statements of the Conditional Final Theorems:**
  - `Erdos149.c6free_strong_clique_bound_deg5_conditional` ([`SoundnessC6_D5.lean:32-44`](file:///workspace/research/STRC6/d5_batch/SoundnessC6_D5.lean#L32-L44)): assumes `hUNSAT : ∀ p ∈ leavesD5List, ∀ σ : ℕ → Bool, evalCNF σ (cnfD5 p) = false`, `{N : ℕ}`, `G : SimpleGraph (Fin N)`, `Erdos149.MaxDegreeLe G 5`, `C : Finset (Sym2 (Fin N))`, `∀ e ∈ C, e ∈ G.edgeSet`, `∀ e₁ ∈ C, ∀ e₂ ∈ C, Erdos149.StrongAdj G e₁ e₂`, and `C6Free G`; concludes `C.card ≤ 15`.
  - `Erdos149.c6free_strong_clique_bound_deg5_mathlib` ([`SoundnessC6_D5.lean:101-117`](file:///workspace/research/STRC6/d5_batch/SoundnessC6_D5.lean#L101-L117)): assumes the same `hUNSAT`, `{N : ℕ}`, `G : SimpleGraph (Fin N)` `[DecidableRel G.Adj]`, `G.maxDegree ≤ 5`, `¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6`, `C : Finset (Sym2 (Fin N))`, `∀ e ∈ C, e ∈ G.edgeSet`, and `∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ he₁ he₂, G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2`; concludes `C.card ≤ 15`.
  - The conditional hypothesis `hUNSAT` is **exactly** "each of the 180 leaves in `leavesD5List` has `cnfD5 p` unsatisfiable", and it is discharged **solely** by external emission + CaDiCaL + `cake_lpr_safe`.
- **2(b) Cut Clauses Are Proved Sound in Lean (Not Assumed):**
  - In [`CNFC6_D5.lean:197-198`](file:///workspace/research/STRC6/d5_batch/CNFC6_D5.lean#L197-L198), `cnfD5Gen` combines upfront generative anchor cuts (`anchorC6Tuples p`) and residual CEGAR cuts (`p.extraCuts`) and filters the combined list by `validC6Tuple p.n` (checking all 6 vertices `< p.n` and all $\binom{6}{2} = 15$ pairwise inequalities).
  - [`BridgeD5.lean:60-110`](file:///workspace/research/STRC6/d5_batch/BridgeD5.lean#L60-L110) (`c6CutClauseD5_sound`, `c6CutClausesD5_sound`) proves that for ANY `C6Free` graph `G` and ANY valid 6-tuple `t`, `evalClause (baseAssign n G C) (c6CutClause n t) = true` (falsifying all 6 negative edge literals constructs an injective cyclic `Fin 6 → Fin n` contradicting `hC6`).
  - [`CNFC6_D5.lean:208-212`](file:///workspace/research/STRC6/d5_batch/CNFC6_D5.lean#L208-L212) (`filter_validC6Tuple_all`) guarantees all retained cuts pass `validC6Tuple p.n`, and [`BridgeD5.lean:324-332`](file:///workspace/research/STRC6/d5_batch/BridgeD5.lean#L324-L332) transfers satisfaction to the extended assignment `σ` via `evalCNF_congr_lt` since `c6CutClauses_valid` confines cut variables to `< baseTop sw.n'`.
  - Independent check of `CutsD5_r5..r10`: **`2,623 / 2,623` residual tuples** (`28 + 1156 + 840 + 496 + 103 + 0`) are valid 6-tuples (`0` invalid, `0` silently dropped).
- **2(c) Faithful Lean-to-DIMACS Emission (`EmitC6_D5.lean`):**
  - [`EmitC6_D5.lean:28-43`](file:///workspace/research/STRC6/d5_batch/EmitC6_D5.lean#L28-L43): `emitLeafD5` evaluates `let (cls, nextTop) := cnfD5Gen p 5 16; let nv := nextTop - 1` directly — definitionally identical to `cnfD5 p` and `cnfD5NumVars p` (`CNFC6_D5.lean:200-204`). It is **not** a separate re-implementation.
  - Header is `p cnf {nv} {cls.length}`; each clause is serialized as `String.intercalate " " (c.map toString) ++ " 0"`, matching `evalLit` ([`v2_B4/l149/CNF.lean:33-36`](file:///workspace/research/STRC6/v2_B4/l149/CNF.lean#L33-L36)) where positive `v : ℤ` evaluates to `σ v` and negative `-v` evaluates to `!(σ v)`.
  - `cnfD5List_valid` proves `ValidCNF (cnfD5NumVars p + 1) (cnfD5 p)` for all `p ∈ leavesD5List`, ruling out `0`-literals and out-of-range variables.
  - `EmitC6_D5.groupLeavesD5 "all"` (`leavesD5_r5 ++ ... ++ leavesD5_r10`) was kernel-verified definitionally equal (`rfl`) to `LeavesD5.leavesD5List`, and all 180 leaves have pairwise distinct `(n, r0, mode)` keys (verified via per-band `hasNoDups` + disjoint fixed `r0` in `AuditCheck.lean`), guaranteeing no filename collisions.
- **2(d) Complete Coverage (`leavesD5List_covered`) & Sound Mode Specialization:**
  - [`ProfileSortD5.lean:789-831`](file:///workspace/research/STRC6/d5_lemmas/ProfileSortD5.lean#L789-L831) (`c6free_d5_reduce_and_sort_unordered`) proves that any `C6Free` `(G, C)` with `Δ ≤ 5, |C| ≥ 16` reduces to `sw : ProfileSortedWitness 5 16` with `(sw.n', sw.r₀) ∈ casesD5C6`, `(sw.k11, sw.k10, sw.k01) ∈ profiles5 sw.r₀` (using `swap01` via `orientAnchorDeg` on `ReducedWitness`, avoiding `ReducedWitness6.hseed_orient`), `sw.r₀ = 9 → 1 ≤ sw.k11 → sw.n' ≤ 15` (justified by proved [`OPathFreeD5.lean:1373-1388`](file:///workspace/research/STRC6/d5_lemmas/OPathFreeD5.lean#L1373-L1388) `lemma4_bounds_5_16_c6_tight` / `c6free_O_bounds_d5`), and `C6Free sw.G'`.
  - [`LeavesD5.lean:144-207`](file:///workspace/research/STRC6/d5_batch/LeavesD5.lean#L144-L207) (`leavesD5List_covered`) matches every `(sw.n', sw.r₀, sw.k11, sw.k10, sw.k01)` to a `LeafCompat`-compatible leaf in `leavesD5List`:
    - `r0 ∈ {5, 6}`: `unsplit` leaves (`LeafCompat` requires only `n, r0`, covering all profiles simultaneously).
    - `r0 = 7` (`n ∈ 7..18` with `useT2a = true`, `n ∈ 19..21` with `useT2a = false`): `light` leaves covering all 6 profiles of `profiles5 7`. Setting `useT2a = false` simply omits optional Type-2a $C_6$ blocking clauses, making the CNF strictly weaker (more conservative) and dropping zero cases.
    - `r0 = 8`: `light` leaves covering all `13 × 4 = 52` `(n, prof)` pairs.
    - `r0 = 9`: `light` leaves covering all `8 × 2 - 1 = 15` pairs; the sole excluded case `(16, 9, (1, 3, 3))` satisfies `1 ≤ sw.k11 ∧ sw.n' = 16`, discharged directly by `hr9 rfl hbad.1` (`sw.n' ≤ 15`).
    - `r0 = 10`: `r10Light` leaves for `n ∈ {10, 12, 14, 16}` (odd `n` eliminated by proved `reduced_even_of_odd_delta`); `r10LightBaseCNF_sound` ([`BridgeD5.lean:287-309`](file:///workspace/research/STRC6/d5_batch/BridgeD5.lean#L287-L309)) proves from `reduced_regular_at_two_delta` that `sw.k11 = 0, sw.k10 = 4, sw.k01 = 4`, `deg = 5`, and `b1ZeroClausesD5` holds.
  - Auxiliary variable disjointness in `lightBaseCNF_sound` ([`BridgeD5.lean:234-285`](file:///workspace/research/STRC6/d5_batch/BridgeD5.lean#L234-L285)) is verified: `degBlocks` starts at `baseTop0 = (cnfGen ...).2 ≥ baseTop n`, so `chainBlocks_sound` preserves all `cnfGen` and `baseAssign` variables untouched.
- **2(e) Fidelity to Intended $\Delta = 5$ Bound & Non-Vacuity:**
  - `c6free_strong_clique_bound_deg5_mathlib` uses pure Mathlib definitions directly (`SimpleGraph.maxDegree`, `SimpleGraph.Walk.IsCycle`, `SimpleGraph.edgeSet`, `SimpleGraph.lineGraph.edist ≤ 2`, `Finset.card ≤ 15`), with `strongAdj_of_lineGraph_edist_le_two` and `c6Free_of_no_isCycle6` faithfully bridging to `Erdos149`. Matches `D5_NEXT_PLAN.md §1` and `v2_B4/SoundnessC6.lean` ($\Delta = 4$).
  - Non-vacuity and sharpness are proved unconditionally inside Lean by `hairyK5_sharpness` ([`HairyK5.lean`](file:///workspace/research/STRC6/d5_batch/HairyK5.lean), [`SoundnessC6_D5.lean:119-124`](file:///workspace/research/STRC6/d5_batch/SoundnessC6_D5.lean#L119-L124)), exhibiting a 10-vertex graph with `maxDegree ≤ 5`, `C6Free`, and a strong clique of size `15`.

### 2.2 Zero-Reuse From-Scratch Lean Rebuild, Static Hygiene & Axiom Audit

Copied **only `.lean` source files** (`0` `.olean` files) for all `25` modules into `/tmp/D5AUDIT/lean/` and compiled strictly sequentially one module at a time via `/workspace/research/STRC6/run_low_d5.sh 3000` with `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -j1 -M 3000 -s 65536 -R /tmp/D5AUDIT/lean` and `LEAN_PATH="$FC_LP:/tmp/D5AUDIT/lean"` (asserted `'STRC6' not in LEAN_PATH`):

| # | Module | Origin | `rc` | Warnings | Wall (s) | Peak RSS (MB) | `.olean` (bytes) |
|---:|---|---|---:|---:|---:|---:|---:|
| 1 | `Reduction` | `v2_B4/l149/` | 0 | 0 | 5.00 | 1,906.6 | 2,513,568 |
| 2 | `Reduction6` | `v2_B4/l149/` | 0 | 0 | 4.19 | 1,911.3 | 2,284,536 |
| 3 | `Lemmas6` | `v2_B4/l149/` | 0 | 0 | 8.27 | 2,017.6 | 3,917,376 |
| 4 | `CNF` | `v2_B4/l149/` | 0 | 0 | 11.34 | 1,782.4 | 4,689,496 |
| 5 | `Soundness` | `v2_B4/l149/` | 0 | 0 | 7.81 | 1,986.5 | 3,895,904 |
| 6 | `HkDisproof` | `v2_B4/` | 0 | 0 | 12.79 | 1,848.2 | 5,900,544 |
| 7 | `HkBridge` | `v2_B4/` | 0 | 0 | 2.07 | 1,713.4 | 1,050,328 |
| 8 | `ReductionC6` | `v2_B4/` | 0 | 0 | 1.17 | 1,860.3 | 167,248 |
| 9 | `CasesC6` | `v2_B4/` | 0 | 0 | 2.51 | 1,909.0 | 1,017,184 |
| 10 | `CNFC6` | `v2_B4/` | 0 | 0 | 1.16 | 1,547.9 | 192,568 |
| 11 | `BoundsD5` | `d5_lemmas/` | 0 | 0 | 5.76 | 2,024.0 | 2,629,464 |
| 12 | `OPathFreeD5` | `d5_lemmas/` | 0 | 0 | 13.00 | 2,176.4 | 5,404,528 |
| 13 | `Swap01D5` | `d5_lemmas/` | 0 | 0 | 2.21 | 1,911.9 | 642,256 |
| 14 | `ProfileSortD5` | `d5_lemmas/` | 0 | 0 | 15.80 | 2,190.0 | 7,305,272 |
| 15 | `CNFC6_D5` | `d5_batch/` | 0 | 0 | 2.06 | 1,931.2 | 1,019,912 |
| 16 | `BridgeD5` | `d5_batch/` | 0 | 0 | 2.66 | 1,952.6 | 1,643,904 |
| 17 | `CutsD5_r5` | `d5_batch/` | 0 | 0 | 1.20 | 1,897.5 | 186,880 |
| 18 | `CutsD5_r6` | `d5_batch/` | 0 | 0 | 4.13 | 2,030.2 | 4,508,664 |
| 19 | `CutsD5_r7` | `d5_batch/` | 0 | 0 | 3.54 | 1,985.0 | 3,158,544 |
| 20 | `CutsD5_r8` | `d5_batch/` | 0 | 0 | 2.30 | 1,948.3 | 1,956,816 |
| 21 | `CutsD5_r9` | `d5_batch/` | 0 | 0 | 1.27 | 1,904.2 | 612,328 |
| 22 | `CutsD5_r10` | `d5_batch/` | 0 | 0 | 1.13 | 1,895.4 | 28,424 |
| 23 | `LeavesD5` | `d5_batch/` | 0 | 0 | 3.28 | 1,947.4 | 651,888 |
| 24 | `HairyK5` | `d5_batch/` | 0 | 0 | 2.65 | 1,889.3 | 506,640 |
| 25 | `SoundnessC6_D5` | `d5_batch/` | 0 | 0 | 1.75 | 1,921.9 | 517,136 |
| 26 | `AuditCheck` *(auditor)* | `/tmp/D5AUDIT/` | 0 | 0 | — | — | verified |

- **Static grep** across all `d5_batch/*.lean` for `\b(sorry|admit|native_decide|ofReduceBool|trustCompiler|implemented_by|extern|axiom|opaque|unsafe|partial|csimp)\b`: **`0` matches** (and `0` code matches across `d5_lemmas/`, `v2_B4/`, `l149/`).
- **Independent `#print axioms` (`AuditCheck.lean`):** All **26 / 26** exported theorems across `CNFC6_D5`, `BridgeD5`, `LeavesD5`, `HairyK5`, and `SoundnessC6_D5` depend strictly on `⊆ {propext, Classical.choice, Quot.sound}` (`leavesD5List_length`: `[propext]`; `profileUnitClausesD5_valid`, `leavesD5List_valid_params`: `[propext, Quot.sound]`; remaining 23 theorems including `cnfD5List_valid`, `c6free_5_16_implies_cases_sat`, `c6free_strong_clique_bound_deg5_conditional`, `c6free_strong_clique_bound_deg5_mathlib`, `hairyK5_sharpness`: `[propext, Classical.choice, Quot.sound]`).

---

## 3. Certificate Re-Emission & Full 180/180 LRAT Re-Verification

1. **Fresh Re-Emission of All 180 CNFs:** Executed our rebuilt `/tmp/D5AUDIT/lean/EmitC6_D5.lean` (`LEAN_PATH="$FC_LP:/tmp/D5AUDIT/lean"`, zero `STRC6` paths) sequentially per group `r5..r10` via `run_low_d5.sh 3000` into `/tmp/D5AUDIT/cnf/`:
   - Group wall / peak RSS: `r5` (`1.22 s`, `1,900.0 MB`), `r6` (`1.78 s`, `1,904.0 MB`), `r7` (`4.01 s`, `1,903.9 MB`), `r8` (`3.53 s`, `1,906.0 MB`), `r9` (`1.72 s`, `1,901.7 MB`), `r10` (`1.87 s`, `1,901.7 MB`).
   - **Byte-identity:** **`180 / 180`** freshly emitted CNFs are **100% SHA-256 identical** to [`manifests/lean_cnf_sha256.txt`](file:///workspace/research/STRC6/d5_batch/manifests/lean_cnf_sha256.txt) AND `/tmp/D5BATCH/cnf_lean/`.
   - **DIMACS structural audit:** **`180 / 180` PASS** — exact header `p cnf V C`, exact clause count `C`, **`0` empty clauses**, `0` interior zero literals, every literal `1 ≤ |l| ≤ V`, `max_vars = 5,395`, `max_clauses = 34,504`, total `34,541,376` bytes (`32.941 MiB`).
2. **Independent Replay of All 180 LRAT Proofs (`cake_lpr_safe`):** Decompressed each `/tmp/D5BATCH/lrat_xz/<leaf>.lrat.xz` one at a time via `xz -dc` to `/tmp/D5AUDIT/tmp_lrat/`, verified directly against our **freshly re-emitted** `/tmp/D5AUDIT/cnf/<leaf>.cnf` via `run_low_d5.sh 2500 /workspace/tools/cake_lpr/cake_lpr_safe`, deleted each transient `.lrat` immediately after checking, and required `rc == 0` AND stdout ending with `"s VERIFIED UNSAT"` (zero reliance on `results.jsonl`):
   - **Result:** **`180 / 180 s VERIFIED UNSAT`** (`0` failures, `0` skips).
   - **Totals:** Total uncompressed LRAT = `82,716,740` bytes (`78.885 MiB` / `82.717 MB`), total replay wall = `48.46 s` (including one `30 s` `run_low_d5.sh` memory-gate yield on `n8_r7_p0_3_2_t2a`), peak `cake_lpr` RSS = **`941.04 MB`** on `n16_r9_p0_4_3_t2a` (`16.276 MB` LRAT, `1.23 s`).

---

## 4. Truly Independent From-Scratch Cross-Check

Wrote a completely standalone encoder, CEGAR loop, disk-DIMACS $C_6$ cut auditor, and brute-force witness verifier in `/tmp/D5AUDIT/step4_indep.py` with **zero imports or shared code** from `d5_batch/` or `d5_reenc/`:
- **Distinct encoding choices:** Compact clique-first variable numbering (omitting impossible `{0,1} × O` variables), from-scratch binary-tree unary merger for `at_most`/`at_least` cardinality, downward-implication suffix comparator for `SB2`, canonical brute-force DFS 6-cycle finder for CEGAR, disk re-parse verifying every cut clause is a connected 2-regular 6-vertex simple $C_6$ of 6 negative edge literals, and independent CaDiCaL binary LRAT + `cake_lpr_safe` certification.

### 4.1 Non-Vacuity SAT Controls (Brute-Force Verified)

| Control | Mode / Profile | `n, r0, T` | CEGAR Iters / Cuts | Vars / Clauses | Brute-Force Decoded Witness Stats | Status |
|---|---|---|---:|---:|---|---|
| `ctrl_hairyK5_n10_r6_T15` | `unsplit` | `10, 6, 15` | `28` / `449` | `397` / `2,374` | `|E|=15, |C|=15, max_deg=5, min_deg=1, prof=(0,4,0), C6-free=True` (**Hairy $K_5$**) | **`SAT_VERIFIED`** |
| `ctrl_light_n10_r7_p032_T12` | `light (0,3,2)` | `10, 7, 12` | `4` / `12` | `706` / `2,467` | `|E|=16, |C|=12, max_deg=5, min_deg=2, prof=(0,3,2), C6-free=True` | **`SAT_VERIFIED`** |
| `ctrl_unsplit_n12_r6_T14` | `unsplit` | `12, 6, 14` | `61` / `669` | `596` / `4,897` | `|E|=15, |C|=14, max_deg=5, min_deg=1, prof=(1,0,3), C6-free=True` | **`SAT_VERIFIED`** |

### 4.2 Real $T = 16$ UNSAT Leaves (10 Hardest + 5 Random `seed=20261128` + 3 Band Representatives)

Zero SAT witnesses were encountered on any real $T = 16$ leaf; all **18 / 18** were independently certified **`s VERIFIED UNSAT`** via CaDiCaL binary LRAT + `cake_lpr_safe`:

| Selection Group | Leaf ID | Mode | Iters | Audited $C_6$ Cuts (CEGAR) | Indep Vars / Clauses | LRAT (MB) | `cake` RSS (MB) | Wall (s) | Status |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| Hardest #1 | `n16_r9_p0_4_3_t2a` | `light (0,4,3)` | 1 | 4,014 (0) | 2,180 / 14,558 | 14.138 | 851.85 | 5.28 | **`VERIFIED UNSAT`** |
| Hardest #2 | `n14_r8_p2_2_2_t2a` | `light (2,2,2)` | 1 | 2,988 (0) | 1,565 / 9,397 | 3.718 | 250.94 | 1.28 | **`VERIFIED UNSAT`** |
| Hardest #3 | `n15_r8_p0_4_2_t2a` | `light (0,4,2)` | 1 | 2,518 (0) | 1,818 / 10,219 | 5.062 | 324.00 | 1.99 | **`VERIFIED UNSAT`** |
| Hardest #4 | `n15_r8_p0_3_3_t2a` | `light (0,3,3)` | 1 | 2,394 (0) | 1,818 / 10,095 | 3.960 | 255.97 | 1.44 | **`VERIFIED UNSAT`** |
| Hardest #5 | `n16_r8_p0_4_2_t2a` | `light (0,4,2)` | 1 | 3,576 (0) | 2,082 / 12,693 | 2.619 | 184.04 | 1.10 | **`VERIFIED UNSAT`** |
| Hardest #6 | `n14_r8_p0_4_2_t2a` | `light (0,4,2)` | 2 | 1,992 (264) | 1,565 / 8,401 | 0.872 | 78.97 | 0.68 | **`VERIFIED UNSAT`** |
| Hardest #7 | `n15_r8_p1_3_2_t2a` | `light (1,3,2)` | 1 | 3,316 (0) | 1,818 / 11,017 | 2.157 | 157.99 | 0.93 | **`VERIFIED UNSAT`** |
| Hardest #8 | `n16_r8_p0_3_3_t2a` | `light (0,3,3)` | 1 | 3,348 (0) | 2,082 / 12,465 | 1.912 | 146.98 | 0.80 | **`VERIFIED UNSAT`** |
| Hardest #9 | `n17_r8_p0_4_2_t2a` | `light (0,4,2)` | 1 | 1,416 (0) | 2,363 / 12,082 | 1.486 | 113.97 | 0.72 | **`VERIFIED UNSAT`** |
| Hardest #10 | `n15_r8_p2_2_2_t2a` | `light (2,2,2)` | 1 | 4,348 (0) | 1,818 / 12,049 | 1.448 | 115.95 | 0.71 | **`VERIFIED UNSAT`** |
| Random #1 | `n10_r8_p0_3_3_t2a` | `light (0,3,3)` | 1 | 414 (0) | 753 / 2,925 | 0.042 | 21.69 | 0.15 | **`VERIFIED UNSAT`** |
| Random #2 | `n8_r7_p2_2_1_t2a` | `light (2,2,1)` | 1 | 174 (0) | 420 / 1,287 | 0.008 | 21.69 | 0.13 | **`VERIFIED UNSAT`** |
| Random #3 | `n7_r7_p3_1_1_t2a` | `light (3,1,1)` | 1 | 150 (0) | 329 / 915 | 0.006 | 21.69 | 0.13 | **`VERIFIED UNSAT`** |
| Random #4 | `n10_r5_unsplit_t2a` | `unsplit` | 2 | 576 (36) | 339 / 1,490 | 0.023 | 21.69 | 0.18 | **`VERIFIED UNSAT`** |
| Random #5 | `n14_r9_p1_3_3_t2a` | `light (1,3,3)` | 2 | 3,090 (300) | 1,646 / 10,442 | 0.143 | 35.96 | 0.26 | **`VERIFIED UNSAT`** |
| Band Rep (`r0=6`) | `n12_r6_unsplit_t2a` | `unsplit` | 21 | 2,644 (532) | 594 / 4,731 | 0.504 | 51.93 | 1.37 | **`VERIFIED UNSAT`** |
| Band Rep (`not2a`) | `n21_r7_p3_1_1_not2a` | `light (3,1,1)` | 1 | 3,608 (0) | 3,599 / 19,051 | 0.133 | 49.98 | 0.23 | **`VERIFIED UNSAT`** |
| Band Rep (`r0=10`) | `n16_r10_r10light` | `r10Light` | 1 | 4,992 (0) | 2,271 / 18,022 | 1.695 | 142.89 | 0.67 | **`VERIFIED UNSAT`** |

---

## 5. Adversarial Tamper Suite (Isolated Under `/tmp/D5AUDIT/tamper/`)

All **10 / 10** adversarial mutations were cleanly caught:

| ID | Tamper Mutation | Expected | Observed Result | Outcome |
|---|---|---|---|---|
| **T1a** | Flip sign of literal 0 in base clause 1 of `n10_r5_unsplit_t2a.cnf`, run `cake_lpr_safe` | Reject (no `s VERIFIED UNSAT`) | `stdout = ''`, `stderr`: `c Checking failed at line: 752. Reason: clause index has no reduction sequence: 2654` (`rc = 0`, no `s VERIFIED UNSAT`) | **CAUGHT** |
| **T1b** | Flip sign of literal 0 in last clause (residual $C_6$ cut) of `n10_r5_unsplit_t2a.cnf`, run `cake_lpr_safe` | Reject (no `s VERIFIED UNSAT`) | `stdout = ''`, `stderr`: `c Checking failed at line: 1240. Reason: clause not empty or singleton after reduction` (`rc = 0`, no `s VERIFIED UNSAT`) | **CAUGHT** |
| **T1c** | Flip 1 bit at midpoint of binary `n10_r5_unsplit_t2a.lrat`, run `cake_lpr_safe` | Reject (no `s VERIFIED UNSAT`) | `stdout = ''`, `stderr`: `c Checking failed at line: 1209. Reason: clause index has no reduction sequence: 3224` (`rc = 0`, no `s VERIFIED UNSAT`) | **CAUGHT** |
| **T2a** | Drop leaf `(16, 9, (0, 4, 3))` from `CutsD5_r9.lean` AND adjust lengths `15 → 14`, `180 → 179` | Lean error in `LeavesD5` | `rc = 1` at `LeavesD5.lean:112:0`: `error: Not a definitional equality` (`r9_cov_ok` fails!) | **CAUGHT** |
| **T2b** | Drop `++ leavesD5_r10` from `leavesD5List` in `LeavesD5.lean` | Lean error in `LeavesD5` | `rc = 1` at `LeavesD5.lean:21:59`: `error: unsolved goals` | **CAUGHT** |
| **T3a** | Strengthen bound `C.card ≤ 15` → `C.card ≤ 14` in `SoundnessC6_D5.lean` | Lean error | `rc = 1` at `SoundnessC6_D5.lean:40:35`: `error: omega could not prove the goal` | **CAUGHT** |
| **T3b** | Change `T: 16 → 15` consistently across `CNFC6_D5.lean` (`cnfD5`, `cnfD5NumVars`, `cnfD5_valid`) | Lean error in `BridgeD5` | `CNFC6_D5` compiles (`rc = 0`), then `BridgeD5` fails `rc = 1` at `BridgeD5.lean:341:4`: `error: Type mismatch` | **CAUGHT** |
| **T3c** | Emit Lean `cnfD5Gen p 5 15` for `(10, 6)` unsplit and solve with CaDiCaL | SAT (breaks UNSAT) | `rc = 10`, `s SATISFIABLE` (non-vacuous Hairy $K_5$ regime) | **CAUGHT** |
| **T4** | Replace proof body of `c6free_strong_clique_bound_deg5_conditional` with `sorry` | Warning + `sorryAx` | Warning `declaration uses \`sorry\`` AND `#print axioms` exposes `sorryAx` on both `_conditional` and `_mathlib` | **CAUGHT** |
| **T5** | Inject invalid 6-tuple `(0, 1, 2, 3, 4, 4)` into `cuts_n7_r5_unsplit_t2a` | Dropped by `validC6Tuple` filter; caught by audit | Re-emitted `n7_r5_unsplit_t2a.cnf` stayed **100% SHA-256 identical** (malformed tuple safely dropped before emission); `AuditCheck.lean` failed `rc = 1` | **CAUGHT** |

*(Note on `cake_lpr` exit code, confirmed in `T1a/T1b/T1c`: `cake_lpr` exits `0` even on failed proof checks, so requiring exact `"s VERIFIED UNSAT"` on `stdout` is mandatory and was enforced across all 180 checks.)*

---

## 6. Conditions & Minor Non-Soundness Observations

Zero soundness, mathematical, formalization, or certificate defects were found. The verdict is **`PASS-WITH-CONDITIONS`** solely to preserve explicit TCB and archival conditions (matching [`VERIFY_B4.md`](file:///workspace/research/STRC6/VERIFY_B4.md)):

1. **Condition C1 (External UNSAT TCB Disclosure):** The Lean theorems `c6free_strong_clique_bound_deg5_conditional` and `c6free_strong_clique_bound_deg5_mathlib` are formally **conditional** on `hUNSAT`. Any statement of the unconditional $\omega_S(G) \le 15$ bound must explicitly disclose the external TCB: Lean `v4.33.1` + `[propext, Classical.choice, Quot.sound]` + `#eval` DIMACS emission (`EmitC6_D5.lean`) + HOL4/CakeML-verified `cake_lpr` (`cake_lpr.bin` / `cake_lpr_safe`) certifying all 180 binary LRAT refutations.
2. **Condition C2 (Upstream Minimal `L149` Derivatives):** Inherited from [`VERIFY_B4.md`](file:///workspace/research/STRC6/VERIFY_B4.md) Condition C1: the 5 `l149/*.lean` files (`v2_B4/l149/`) are minimal audited derivatives of `/workspace/research/L149/` (targeted imports + `_inv`/`_base` generalizations; unchanged since `v2_B4/`, verified `33/33 OK` in `INPUT_HASHES.sha256` and rebuilt from scratch here).
3. **Condition C3 (Volatile `/tmp/D5BATCH/` Proof Archive):** Per Dee's `/workspace` disk-budget override, the 180 `.lrat.xz` proof files (`32.175 MiB`) and 180 `.cnf` files (`32.941 MiB`) reside under `/tmp/D5BATCH/` with only their SHA-256 manifests persisted in `STRC6/d5_batch/manifests/`. If long-term offline replay without re-solving (~40 s CaDiCaL CPU) is required, `/tmp/D5BATCH/lrat_xz/` should be archived off `/tmp`.

### Informational Notes (Zero Soundness Impact)
- **`EmitC6_D5.lean` import factoring:** `EmitC6_D5.lean` imports `CutsD5_r5..r10` directly and defines `groupLeavesD5 "all"` as `leavesD5_r5 ++ ... ++ leavesD5_r10` rather than importing `LeavesD5.leavesD5List`; we kernel-verified definitional equality (`rfl`) between the two expressions in `AuditCheck.lean`.
- **`run_low_d5.log` audit appends:** `manifests/d5_batch_artifacts.sha256` passed `50/50 OK` prior to this audit; running `run_low_d5.sh` during the audit appended timestamped audit log lines to `STRC6/d5_batch/run_low_d5.log` while all `49/49` other artifact hashes remain unchanged.
- **Units in `BATCH_REPORT.md`:** `BATCH_REPORT.md` reports binary MiB labeled as `MB` (`78.885 MiB` = `82,716,740` bytes uncompressed LRAT; `32.941 MiB` = `34,541,376` bytes CNFs) — exact byte agreement.
- **`Fin N` quantification:** The top theorems quantify over all `{N : ℕ} (G : SimpleGraph (Fin N))`, which is equivalent to all finite simple graphs `[Fintype V]` up to isomorphism via `Fintype.equivFin V`.

---

## 7. Cleanup & Final Integrity Check

- All audit scratch under `/tmp/D5AUDIT/` was removed upon completion.
- All files in `STRC6/` (excluding `d5_batch/AUDIT.md`, `d5_batch/AUDIT.md.sha256`, and `run_low_d5.sh` log appends in `d5_batch/run_low_d5.log`) and `/tmp/D5BATCH/` remain completely untouched (`INPUT_HASHES.sha256`: `33/33 OK`; `d5_lemmas/HASHES.sha256`: `9/9 OK`; `d5_batch_artifacts.sha256` non-log: `49/49 OK`; `/tmp/D5BATCH/{cnf_lean,lrat_xz}`: `180/180 + 180/180 OK`).

Verdict: PASS-WITH-CONDITIONS
