# Independent Verification Report: $k = 3$, $\Delta = 6$ ($\omega'_2(G) \le 20$ for $C_6$-Free Graphs with $\Delta(G) \le 6$)

- **Target Directory:** `/workspace/research/STRC6/d6sat/`
- **Verifier Role:** Fresh, independent verification (`BRIEF_D6VERIFY.md`)
- **Date:** 2026-11-30 (PST)
- **Toolchain:** `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean`
- **Isolation & Rules Compliance:** All scratch files, copied `.lean` sources, freshly built `.olean`s, re-emitted `.cnf`s, decompressed transient `.lrat`s, audit Lean files, and tamper tests live strictly under `/tmp/d6v/`. `/tmp/D6SAT` is read-only (never reused for `.olean`s; `/tmp/D6SAT/lrat_xz/` read-only for LRAT decompression; `/tmp/D6SAT/vmhwm.log` read-only for watcher VmHWM reporting). All heavy Lean jobs run strictly sequentially through `/workspace/research/STRC6/run_low_lean_candidate_v3.sh`, and all `cake_lpr_safe` checks run strictly sequentially through `/workspace/research/STRC6/d6sat/run_low_d6.sh`.

---

## (1) Checksum Verification (`HASHES.sha256` and Plan/Critique `.sha256` Files)

1. **`STRC6/d6sat/HASHES.sha256`:**
   - Ran `cd /workspace/research/STRC6/d6sat && sha256sum -c HASHES.sha256`.
   - Result: **158 / 158 OK** (`0` failed, `0` missing).
   - Files on disk in `STRC6/d6sat/` excluded from `HASHES.sha256` (as documented in `BUILD_REPORT.md` §7.4): `HASHES.sha256`, `BUILD_REPORT.md`, `BUILD_PROGRESS.md`, and 5 bytecode cache files under `tools/__pycache__/*.pyc` (plus our newly written `VERIFY_D6.md`). Zero `.lean` sources, manifests, or scripts are excluded.
2. **Plan, Critique, Errata, and Runner-Review `.sha256` files:**
   - `PLAN_D6.md.sha256`: `PLAN_D6.md: OK` (`4c566370...`)
   - `PLAN_D6_v2.md.sha256`: `PLAN_D6_v2.md: OK` (`bba6a64b...`)
   - `PLAN_D6_v2_CHECK.md.sha256`: `PLAN_D6_v2_CHECK.md: OK` (`4b5544cd...`)
   - `PLAN_D6_v2_ERRATA.md.sha256`: `d6sat/PLAN_D6_v2_ERRATA.md: OK` (`c7699e56...`; note: path recorded relative to `/workspace/research/STRC6/`)
   - `CRITIQUE_D6.md.sha256`: `CRITIQUE_D6.md: OK` (`ee6db2f3...`)
   - `RUNNER_REVIEW.md.sha256`: `RUNNER_REVIEW.md: OK` (`3dc2695e...`)
   - `RUNNER_REVIEW2.md.sha256`: `RUNNER_REVIEW2.md: OK` (`7ac4b20a...`)
3. **Trusted Checker Checksum (`/workspace/tools/cake_lpr/cake_lpr.sha256`):**
   - `Makefile: OK`, `basis_ffi.c: OK`, `cake_lpr.S: OK`, `cake_lpr_arm8.S: OK` (**4 / 4 OK**).

**Section (1) Status: PASS**

---

## (2) Independent Cold Lean Rebuild (82 Modules) and `.olean` Hash Comparison

1. **Isolation & Build Method:**
   - Copied **only** the `118` `.lean` source files (`82` `module` files + `36` plain `#eval` emitter scripts `EmitC6_D6_s01..s36.lean`) from `STRC6/d6sat/src/` to `/tmp/d6v/src/`.
   - Independently computed the topological DAG order over all `82` compiled modules directly from their `.lean` import headers (confirmed acyclic, all `82` use `module`, all `36` emitters are plain non-`module`).
   - Built all `82` modules strictly sequentially (1 at a time) into `/tmp/d6v/olean` with `--setup=/tmp/d6v/setup/<mod>.setup.json` (omitting `.olean.private` and `.olean.server`), `-j1 -M 1400 -s 65536 -DElab.async=false -R /tmp/d6v/src`, using ONLY `/workspace/research/STRC6/run_low_lean_candidate_v3.sh` (`need=400` pure-`Init`, `need=700` Mathlib). Verified `/tmp/D6SAT/olean` never appeared in `LEAN_PATH` or any `importArts` entry.
2. **Build Result & Watcher `VmHWM` (`/tmp/D6SAT/vmhwm.log`, read-only):**
   - **82 / 82 modules compiled cleanly** (`rc = 0` on every module, `0` retries for `rc = 75` or `rc = 137`, total wall time `196.32s`).
   - Watcher recorded all `82` Lean processes (`vmhwm_offset` `75654 → 85582`+):
     - **Peak Total `VmHWM` = `932 MB`** (policy `<= 1 GB` / `1,000 MB`, **`0` `OVER_1GB` entries**).
     - Top-5 modules by watcher `VmHWM`:
       1. `D6.E2Bounds_D6`: `932 MB` (`peakAnon+Shmem = 282 MB`, `5.564s`)
       2. `D6.E2Bounds_r10_12`: `921 MB` (`peakAnon+Shmem = 274 MB`, `9.356s`)
       3. `D6.E2Bounds_r9_A`: `904 MB` (`peakAnon+Shmem = 257 MB`, `8.134s`)
       4. `D6.Core.SortedWitness`: `898 MB` (`peakAnon+Shmem = 244 MB`, `8.743s`)
       5. `D6.Core.Budget_B`: `893 MB` (`peakAnon+Shmem = 180 MB`, `4.324s`)
     - Headline modules: `D6.LeavesD6_Data` `511 MB`, `D6.LeavesD6_Cov` `775 MB`, `D6.SoundnessC6_D6_Core` `765 MB`, `D6.SoundnessC6_D6_Mathlib` `800 MB`.
3. **Comparison with `OLEAN_HASHES_build.sha256`:**
   - **80 / 82 `.olean` files match `OLEAN_HASHES_build.sha256` bit-for-bit (exact SHA-256 identity).**
   - The **2** non-matching `.olean` files (`D6/Core/Reduction.olean` and `D6/E2Bounds_D6.olean`) were inspected byte-for-byte against `/tmp/D6SAT/olean` (read-only):
     - `D6/Core/Reduction.olean`: `340,744 B` (`95dc4080...`) vs `340,768 B` (`92ac1068...`). Bytes `0..87` and `89..327952` (the entire compiled environment/declarations; byte `88` is the compacted-region root pointer shifted by `24 B`) are **bit-for-bit identical**. The sole difference is at offset `327984`, where Lean serializes an `unusedVariables` linter warning (`Variable name 'hseed_mem' is not explicitly referenced`) that embeds the input source path (`/tmp/d6v/src/D6/Core/Reduction.lean` vs `/workspace/research/STRC6/d6sat/src/D6/Core/Reduction.lean`).
     - `D6/E2Bounds_D6.olean`: `34,272 B` (`8ddf8f2a...`) vs `34,288 B` (`8e21c794...`). Bytes `0..87` and `89..31512` (the entire compiled environment/declarations; byte `88` shifted by `16 B`) are **bit-for-bit identical**. The sole difference is at offset `31544`, where Lean serializes an `unusedTactic` linter warning (`Unused tactic linter: 'change w.n' - 9 = w.n' - w.r₀' does nothing`) embedding the input source path (`/tmp/d6v/src/D6/E2Bounds_D6.lean` vs `/workspace/research/STRC6/d6sat/src/D6/E2Bounds_D6.lean`).
   - Crucially, **every downstream module** importing `D6.Core.Reduction` and `D6.E2Bounds_D6` (including `Core.Budget_A`, `ReduceD6`, `LeavesD6_Cov`, `SoundnessC6_D6_Core`, and `SoundnessC6_D6_Mathlib`) matched `OLEAN_HASHES_build.sha256` **bit-for-bit**, confirming zero semantic or declaration divergence. *(Note: `replay.sh` built from `-R /workspace/research/STRC6/d6sat/src`, so its cold build embedded the same path string and got `82/82`.)*

**Section (2) Status: PASS** *(82/82 cold compile `rc=0`, max watcher `VmHWM = 932 MB <= 1 GB`, 80/82 exact `.olean` SHA-256 + 2/82 verified path-only linter-message diff)*

---

## (3) Independent CNF Re-Emission (392/392) and `cake_lpr_safe` LRAT Re-Verification (392/392)

1. **Re-Emission from Independent `/tmp/d6v/olean`:**
   - Verified all `36` emitter scripts `EmitC6_D6_s01..s36.lean` match the exact canonical form `import D6.EmitCore_D6` + `import D6.CutsD6_sXX` + `#eval emitShardD6 leavesD6_sXX` covering the exact `36` shard symbols concatenated in `LeavesD6_Data.leavesD6List`.
   - Executed all `36` plain emitters strictly sequentially into `/tmp/d6v/cnf` (`D6_EMIT_DIR=/tmp/d6v/cnf`, `LEAN_PATH=/tmp/d6v/olean:<mlp>`, zero `/tmp/D6SAT/olean` reuse) via `run_low_lean_candidate_v3.sh 400 ... lean -j1 -M 1400 -s 65536 -DElab.async=false`.
   - Result: **36 / 36 shards `rc = 0`** (`35.99s` total wall time), watcher `/tmp/D6SAT/vmhwm.log` recorded all `36` runs with **peak `VmHWM = 473 MB <= 1 GB`** (`0` `OVER_1GB` entries).
   - File set check: exact 1-to-1 match with the `392` `leaf_id`s in `LRAT_MANIFEST.tsv` (`0` extra, `0` missing), total `123,455,177` bytes (`117.74 MiB`).
   - Byte-identity check: **392 / 392 emitted `.cnf` files match `cnf_sha256` in `LRAT_MANIFEST.tsv` bit-for-bit.**
   - Independent DIMACS structural audit on all `392` emitted `.cnf` files: **392 / 392 PASS** (`p cnf <nvars> <nclauses>` matches manifest, exact clause count, `0` empty clauses, every literal satisfies `1 ≤ |l| ≤ nvars`, every clause terminates with `0`).
2. **Sequential LRAT Re-Checking via `cake_lpr_safe`:**
   - For each of the `392` leaves strictly one at a time:
     1. Verified SHA-256 of `/tmp/D6SAT/lrat_xz/<leaf>.lrat.xz` against `LRAT_MANIFEST.tsv` (`392/392` match).
     2. Decompressed `xz -dc /tmp/D6SAT/lrat_xz/<leaf>.lrat.xz > /tmp/d6v/lrat/<leaf>.lrat` and verified uncompressed SHA-256 against `LRAT_MANIFEST.tsv` (`392/392` match).
     3. Ran `/workspace/research/STRC6/d6sat/run_low_d6.sh 1200 /workspace/tools/cake_lpr/cake_lpr_safe /tmp/d6v/cnf/<leaf>.cnf /tmp/d6v/lrat/<leaf>.lrat`.
     4. Immediately deleted `/tmp/d6v/lrat/<leaf>.lrat` after checking (confirmed `/tmp/d6v/lrat/` is empty at end).
   - Result: **392 / 392 `rc = 0` AND stdout ends with `"s VERIFIED UNSAT"`** (`0` failures, `0` retries, `47.06s` total wall time, max single check `0.347s`).

**Section (3) Status: PASS** *(392/392 byte-identical CNFs from independent oleans + 392/392 `s VERIFIED UNSAT`)*

---

## (4) Axiom Audit, Hygiene Grep, and Workspace Cleanliness

1. **Verbatim `#print axioms` (via `/tmp/d6v/AuditTypes.lean` against `/tmp/d6v/olean`, `rc = 0`, `wall = 1.462s`, watcher `VmHWM = 791 MB <= 1 GB`):**
   - Checked **31** declarations spanning headline, sharpness, reduction, bridge, coverage, validity, distinctness, and Mathlib equivalence theorems:
   ```text
   'D6.c6free_strong_clique_bound_deg6_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.hairyK5_d6_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.c6free_strong_clique_deg6_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.c6free_6_21_implies_cases_sat' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.c6free_d6_reduce_and_sort' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.strong_clique_reduction6_c6' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.lemma4_bounds_6_21' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.c6free_e2_bounds_d6' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.leavesD6List_covered' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.cnfD6_sat_of_sorted' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.lightBaseCNF_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.r12LightBaseCNF_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.reduced_T_le_cpairs' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.s11BridgeClausesD6_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.c6CutClauses_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.profileUnitClausesD6_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.b1ZeroClausesD6_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.sorted_witness_sat_cnfGen_base' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.cnfD6List_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.leavesD6List_valid_params' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.leavesD6List_length' depends on axioms: [propext]
   'D6.leavesD6List_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.leavesD6Id_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.specId_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.strongAdj_of_lineGraph_edist_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.strongAdj_to_lineGraph_edist_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.c6Free_iff_no_isCycle6' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.hairyK5Graph6_maxDegreeLe' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.hairyK5Graph6_edges_card' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.hairyK5Graph6_strongClique' depends on axioms: [propext, Classical.choice, Quot.sound]
   'D6.hairyK5Graph6_c6Free' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```
   - All 31 declarations depend strictly on subsets of `{propext, Classical.choice, Quot.sound}`. **Zero** `sorryAx`, **zero** `Lean.ofReduceBool`, **zero** `Lean.trustCompiler`, **zero** custom axioms.
2. **Independent Hygiene Scan Across All 118 `.lean` Files (`STRC6/d6sat/src/D6`):**
   - Checked BOTH comment-stripped code AND raw source text for: `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern`, `opaque`, `unsafe`, `partial`, `set_option`, `local instance`, `attribute [instance]`, `import Mathlib$`, `ofReduceBool`, `trustCompiler`, `import all`.
   - Result: **0 code hits** and **0 raw hits** across all `118` `.lean` files.
   - `#eval` check: **36 code hits**, exclusively in `D6/EmitC6_D6_s01.lean`..`D6/EmitC6_D6_s36.lean` (`0` outside `EmitC6_D6_*`; 1 raw docstring mention in `D6/EmitCore_D6.lean:8`).
   - Extra check on all `instance` / `@[...]` / `attribute [...]` declarations (excluding `@[expose]`): the **only** match in the entire codebase is `D6/LeafParamsD6.lean:162` (`instance : DecidableRel natListLt := fun a b => inferInstanceAs (Decidable (List.Lex (· < ·) a b))`), completely benign.
3. **Workspace Artifact Cleanliness (`STRC6/d6sat/`):**
   - Scanned recursively for `.olean`, `.olean.private`, `.olean.server`, `.ir`, `.ir.sig`, `.cnf`, `.lrat`, `.lrat.xz`, `.drat`, `.core`.
   - Result: **0 forbidden artifact files** (`2.7M` total directory size).

**Section (4) Status: PASS**

---

## (5) Statement Fidelity, Completeness Audit, CNF Semantics, and Deviation Review

1. **Verbatim Elaborated Statements (from `/tmp/d6v/AuditTypes.lean`):**
   ```lean
   D6.c6free_strong_clique_bound_deg6_mathlib : (∀ leaf ∈ D6.leavesD6List,
       ∀ (σ : ℕ → Bool), D6.evalCNF σ (D6.cnfD6 leaf) = false) →
     ∀ {N : ℕ} (G : SimpleGraph (Fin N)) [inst : DecidableRel G.Adj],
       G.maxDegree ≤ 6 →
         (¬∃ u p, p.IsCycle ∧ p.length = 6) →
           ∀ (C : Finset (Sym2 (Fin N))),
             (∀ e ∈ C, e ∈ G.edgeSet) →
               (∀ e₁ ∈ C,
                   ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
                     G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
                 C.card ≤ 20

   D6.hairyK5_d6_sharpness : ∃ G x C,
     G.maxDegree ≤ 6 ∧
       (¬∃ u p, p.IsCycle ∧ p.length = 6) ∧
         C.card = 20 ∧
           (∀ e ∈ C, e ∈ G.edgeSet) ∧
             ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
               G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2
   ```
   *(with `G : SimpleGraph (Fin 15)`, `x : DecidableRel G.Adj`, `C : Finset (Sym2 (Fin 15))`, verified by exact re-typing in `D6VerifyAudit.audit_exact_sharpness` and `audit_exact_headline_fin`)*
2. **Comparison with Target Mathematical Statement:**
   - *"Every $C_6$-free finite simple graph with max degree $\le 6$ has every strong clique (edges pairwise at `lineGraph` distance $\le 2$) of size $\le 20$, sharp."*
   - **Graph class & `Fin N` vs arbitrary `Fintype V`:** `G : SimpleGraph (Fin N)` has no `Fin`-size restriction (`N = 0` verified via `audit_fin0_edge_case`); furthermore, in `/tmp/d6v/AuditTypes.lean` we proved `audit_any_fintype_bound` lifting `c6free_strong_clique_bound_deg6_mathlib` to **any** `{V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]` via `Fintype.equivFin V` (axioms `[propext, Classical.choice, Quot.sound]`).
   - **Maximum degree:** Uses Mathlib `G.maxDegree ≤ 6`; proof reconciles arbitrary `[DecidableRel G.Adj]` with `Classical.propDecidable` via `Subsingleton.elim` (no typeclass trap).
   - **$C_6$-freeness:** Uses Mathlib `¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6`, proved equivalent (`c6Free_iff_no_isCycle6`) to `D6.C6Free G` (injective `Fin 6 → V` with cyclic adjacency).
   - **Strong clique (`lineGraph` distance $\le 2$):** Uses Mathlib `G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2` in `ℕ∞` (avoiding the `SimpleGraph.dist = 0` disconnected-pair trap!), proved equivalent in both directions to `StrongAdj G e₁ e₂` (`strongAdj_of_lineGraph_edist_le_two` / `strongAdj_to_lineGraph_edist_le_two`).
   - **Sharpness & Non-Vacuity:** `D6.hairyK5_d6_sharpness` is completely **unconditional** (zero `hUNSAT` assumption), exhibiting the 15-vertex hairy $K_5$ graph $H_{3,6}$ (`degree = 6` on `{0..4}`, `1` on `{5..14}`, `20` edges, $C_6$-free by pigeonhole `Fin 6 ↪ Fin 5`). In `AuditTypes.lean`, `audit_nonvacuous_instantiation` feeds `hairyK5_d6_sharpness` directly into `c6free_strong_clique_bound_deg6_mathlib`, confirming the upper bound's hypotheses are consistent and tight (`20 ≤ 20`).
3. **Exact Bridge Between SAT Hypothesis `hUNSAT` and Section (3) Discharged Certificates:**
   - `audit_emit_def_eq_leaves` proves **by `rfl`** (zero axioms) that `D6.leavesD6List` equals `leavesD6_s01 ++ ... ++ leavesD6_s36`, the exact 36 symbols emitted by `EmitC6_D6_s01..s36.lean`.
   - `D6.leavesD6List_length` proves `D6.leavesD6List.length = 392`, and `D6.leavesD6Id_nodup` proves all 392 `leafIdD6` filenames are pairwise distinct (preventing any silent filename overwrite during `#eval` emission).
   - `audit_emit_def_eq_cnf` proves **by `rfl`** (zero axioms) that `(D6.cnfD6Gen 6 21 leaf).1 = D6.cnfD6 leaf` and `(D6.cnfD6Gen 6 21 leaf).2 = D6.cnfD6NumVars leaf`, so `EmitCore_D6.emitLeafD6` serializes the **very object** `D6.cnfD6 leaf` appearing in `hUNSAT`.
   - `EmitCore_D6.writeDIMACSStream` was line-audited: writes `p cnf {numVars} {clauses.length}\n` followed by every clause in `clauses` via `String.intercalate " " (c.map toString) ++ " 0\n"` in 256-clause chunks with final non-empty flush.
   - `audit_all_leaves_valid_nonempty` (`D6.cnfD6List_valid`) guarantees every clause in every `D6.cnfD6 leaf` is non-empty and every literal satisfies `l ≠ 0 ∧ l.natAbs ≤ cnfD6NumVars leaf`.
   - `audit_evalCNF_false_iff_unsat` proves in Lean that on any `ValidCNF`, `∀ σ : ℕ → Bool, D6.evalCNF σ f = false` is **logically equivalent (`↔`)** to standard DIMACS unsatisfiability (`¬ ∃ σ, ∀ c ∈ f, ∃ l ∈ c, (0 < l ∧ σ l.natAbs = true) ∨ (l < 0 ∧ σ l.natAbs = false)`).
   - Therefore, Section (3)'s `392/392` `cake_lpr_safe` `s VERIFIED UNSAT` results discharge **exact** `hUNSAT`.
4. **Completeness Chain Audit (`PLAN_D6_v2` §2.2, Read Directly in Lean):**
   - Audited the full Lean chain: `Core/Reduction.lean` (`strong_clique_reduction6_c6`) → `Core/Swap01.lean` (`orientAnchorDeg_spec`) → `ProfileSortD6_Stage1.lean` (`sort_stage1_inv`) → `ProfileSortD6_Stage3.lean` (`sort_stage3_inv`) → `BoundsD6.lean` (`lemma4_bounds_6_21`, 151 cells) → `Core/OPathFree.lean` + `E2Helpers_D6.lean` + `E2Bounds_r10_12.lean` + `E2Bounds_r9_{A,B,043}.lean` + `E2Bounds_D6.lean` (`c6free_e2_bounds_d6`, 73 cells + per-profile `r0 ∈ {9,10,12}` caps) → `ReduceD6.lean` (`c6free_d6_reduce_and_sort`) → `LeavesD6_Data.lean` + `LeavesD6_Cov.lean` (`leavesD6List_covered`) → `BridgeD6_Clauses.lean` + `BridgeD6_Main.lean` (`cnfD6_sat_of_sorted`).
   - Checked all `Nat`-subtraction sites:
     - `sw.n' - 9 ≤ maxO_r9_d6 ...`: guarded by `9 ≤ sw.n'` from `mem_casesD6C6_iff` and `sw.hr₀_le_n'`, used as `9 + (n - 9) = n` in `spec_r9_light_mem` (`LeavesD6_Data.lean:843`). Safe.
     - `r₀ - 2`, `r₀ - 6`: `2 ≤ r₀` in `ReducedWitness`, `6 ≤ r₀` for `(6, 21)`, and `max 1 (r0 - 6)` in `lightBaseCNF` pairs with `reduced_deg_ge_one` and `reduced_min_degree`. Safe.
     - `n - r0 - 1` in `cnfGen` (`lexGeEnc`): when `n - r0 ≤ 1`, evaluates to `0` (`List.range 0 = []`), emitting 0 SB2 comparisons as required. Safe.
   - Checked `leavesD6List_covered`: exhausts all 7 `r₀ ∈ {6..12}` disjuncts of `mem_casesD6C6_iff`, splits `r₀ = 7` into `12 ≤ n' ≤ 21` (light) vs `7..11 ∨ 22..26` (unsplit), matches `maxOr9Bool = maxO_r9_d6` by `rfl`, and pulls back every spec tuple `(n, r0, mode) ∈ specsD6List` via `spec_mem_leavesD6List` to `∃ leaf ∈ leavesD6List, LeafCompat sw leaf`. Zero uncovered cases.
5. **Audit of `BUILD_REPORT.md` Deviations (Plus Unlisted Module Splits):**
   - **`leafKeyD6` + `LeafParamsD6.specId_inj`:** Sound and strengthens modularity. `specsD6List_nodup` is proved by `strictlySortedBy_flatten` + `strictlySortedBy_nodup` on `natListLt`, and `specId_inj` analytically proves `String` `leafIdD6` injectivity via `Nat.underscore_not_in_toDigits` and `Nat.ofDigitChars 10 (Nat.toDigits 10 a) = a`, yielding `leavesD6Id_nodup`. Weakens nothing.
   - **36 Shards / 54 `CutsD6_*` Modules (`9` `_p1`/`_p2` splits) + `shardBucketByN`:** `_p1 ++ _p2` concatenates plain `List C6Tuple` cuts before `LeafD6` construction, shared definitionally by `cnfD6` and `emitLeafD6`. `shardBucketByN_mem` is strictly a soundness-preserving helper proving `s ∈ specsD6List`. Weakens nothing.
   - **Plain `EmitC6_D6_s01..s36` Importing `module` `EmitCore_D6`:** Valid in Lean `v4.33.1`; both emit `cnfD6Gen 6 21` definitionally. Weakens nothing.
   - **Additional Module Splits vs `PLAN_D6_v2`:** `ProfileSortD6_Defs` factored from `ProfileSortD6_Stage1`; `E2Bounds_D6` split into `E2Bounds_r10_12`, `E2Bounds_r9_A`, `E2Bounds_r9_B`, `E2Bounds_r9_043`, `E2Bounds_D6`; `LeafParamsD6` factored for O(1) arithmetic parameter validation (`validLeafParamsD6_of_arith`). Total `82` compiled modules + `36` emitters = `118` `.lean` files. Weakens nothing and keeps every module `≤ 932 MB VmHWM`.

**Section (5) Status: PASS**

---

## (6) Adversarial Tamper Tests on Isolated `/tmp/d6v/tamper/` Copies

All 5 required tamper tests were executed strictly sequentially on isolated copies under `/tmp/d6v/tamper/` via `run_low_lean_candidate_v3.sh` and `run_low_d6.sh 1200` (never modifying `/tmp/d6v/src`, `/tmp/d6v/olean`, or `/workspace`):

| # | Tamper Target | Mutation Applied | Outcome | Diagnostic Evidence |
|---|---|---|---|---|
| **T1** | Upper bound `20 → 19` | Changed `C.card ≤ 20` to `C.card ≤ 19` in `c6free_strong_clique_bound_deg6_mathlib` | **REJECTED** (`rc = 1`, `1.869s`) | Lean kernel error: `Tamper1_Bound19.lean:157:31: error: omega could not prove the goal:` (cannot derive `21 ≤ C.card` from `¬ C.card ≤ 19`) |
| **T2** | Degree bound `6 → 7` | Changed `G.maxDegree ≤ 6` to `G.maxDegree ≤ 7` in `c6free_strong_clique_bound_deg6_mathlib` | **REJECTED** (`rc = 1`, `1.633s`) | Lean kernel error: `Tamper2_Deg7.lean:164:49: error: Application type mismatch` (`G.degree v ≤ 7` fails `MaxDegreeLe G 6`) |
| **T3** | Drop a leaf from `leavesD6List` | Dropped `n30_r8_p4_1_1_not2m` from `CutsD6_s36.lean` (`38 → 37`), rebuilt `CutsD6_s36`, and recompiled `LeavesD6_Data.lean` (both unedited and with `392 → 391`) | **REJECTED** (`rc = 1` unedited; `rc = 1` even with `392 → 391`) | Both `leavesD6List_length` AND coverage `spec_r8_light_mem` fail (`LeavesD6_Data.lean:813:38: error: Tactic 'decide' proved that the proposition ... is false`) |
| **T4** | Flip a clause in an emitted CNF + `cake_lpr_safe` | Flipped first literal of LRAT-cited clause `7` (`-7 0` → `7 0`) in `/tmp/d6v/cnf/n7_r6_unsplit_t1.cnf`; re-checked against decompressed `n7_r6_unsplit_t1.lrat` via `run_low_d6.sh 1200 cake_lpr_safe` (`.lrat` deleted after check) | **REJECTED** (`0.065s`, no `s VERIFIED UNSAT`) | `stdout = ""`, `stderr = "c Checking failed at line: 1. Reason: clause index has no reduction sequence: 371"` |
| **T5** | `sorry` in a bridge lemma | Replaced proof body of `BridgeD6_Main.cnfD6_sat_of_sorted` with `sorry`; rebuilt `BridgeD6_Main → LeavesD6_Cov → SoundnessC6_D6_Core → SoundnessC6_D6_Mathlib` in isolated `/tmp/d6v/tamper/t5` | **FLAGGED** (3 layers: hygiene, compiler warning, `sorryAx`) | Hygiene scan hits `sorry`; Lean emits ``BridgeD6_Main.lean:250:8: warning: declaration uses `sorry` ``; `#print axioms` propagates `sorryAx` across `module`+`--setup` to `'D6.c6free_strong_clique_bound_deg6_mathlib' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]` (while unconditional `hairyK5_d6_sharpness` remains `[propext, Classical.choice, Quot.sound]`) |

**Section (6) Status: PASS** *(5/5 tamper tests rejected or flagged cleanly)*

---

## Global Watcher Memory Summary (`/tmp/D6SAT/vmhwm.log`, Read-Only)

- **Total independent Lean processes logged across Sections (2)–(6):** `129` (`82` cold module rebuilds + `36` CNF emitters + `2` `AuditTypes.lean` runs + `9` tamper compiles).
- **Global Peak Total `VmHWM`:** **`932 MB`** (`/tmp/d6v/src/D6/E2Bounds_D6.lean`, `peakAnon+Shmem = 282 MB`), strictly within the locked **`<= 1 GB` (`<= 1,000 MB`)** policy.
- **Global Peak `RssAnon+RssShmem`:** **`308 MB`** (`/tmp/d6v/src/D6/LeavesD6_Data.lean`).
- **`OVER_1GB` Count:** **`0 / 129`**.

Verdict: PASS
