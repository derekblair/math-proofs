# Independent Verification Report (`STRC6/ffam/` — `F_k` Lean 4 Development)

**Verifier role:** Fresh, independent session following [BRIEF_FFAMV_v2.md](file:///workspace/research/STRC6/BRIEF_FFAMV_v2.md).
**Target directory:** `/workspace/research/STRC6/ffam/` (read-only except this report and its `.sha256`).
**Isolated build directory:** `/tmp/ffamv/` (clean copy of `.lean` sources only; `/tmp/ffam_lean` never referenced or used in `LEAN_PATH`).
**Lean binary & runner:** `/workspace/research/STRC6/run_low_lean_candidate_v3.sh` invoking `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean` directly.

---

## 1. Hash & Input Integrity (`sha256sum -c`)

Executed in `/workspace/research/STRC6/ffam/`:

### `sha256sum -c HASHES.sha256` (exit code 0)
```text
src/FkDisproof.lean: OK
src/FkBridge.lean: OK
BUILD_PROGRESS.md: OK
BUILD_REPORT.md: OK
/tmp/ffam_lean/FkDisproof.olean: OK
/tmp/ffam_lean/FkBridge.olean: OK
```

### `sha256sum -c SHA256SUMS` (exit code 0)
```text
check_F.py: OK
check_F.out: OK
CANDIDATE_F.md: OK
```

### Cleanliness check
- `find /workspace/research/STRC6/ffam -name '*.olean'` returned 0 files.
- `/tmp/ffamv/` did not exist prior to verification.

---

## 2. Clean-Room From-Scratch Rebuild (`/tmp/ffamv/`)

Copied ONLY `src/FkDisproof.lean` and `src/FkBridge.lean` into a newly created `/tmp/ffamv/` (no prebuilt `.olean` files copied; `LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/ffamv"`).

Verified copied source SHA-256s in `/tmp/ffamv/`:
- `FkDisproof.lean`: `95dbcaf97c21b2c07eb31d0d42e553238aaf0ce3624927589943ad2a5dffd877` (matches `HASHES.sha256`)
- `FkBridge.lean`: `724ebb93a70f23923a208916dfcbbbe5c8c274cbab1672d1ae2b16f436bc3d02` (matches `HASHES.sha256`)

Sequential builds via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600 /home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -j1 -M 3000 -s 65536 -R /tmp/ffamv -o /tmp/ffamv/<Module>.olean /tmp/ffamv/<Module>.lean`:

| Module | `rc` | Errors / Warnings | Wall Time | Peak Anon+Shmem | `.olean` Size |
|---|---:|---|---:|---:|---:|
| `FkDisproof` | 0 | 0 / 0 | 25.089 s | 372 MB | 5,891,544 bytes |
| `FkBridge` | 0 | 0 / 0 | 6.490 s | 143 MB | 1,100,864 bytes |

Both modules built cleanly on the first attempt with zero errors and zero warnings (only the in-file `#print axioms` lines were emitted to stdout).

---

## 3. Axiom Audit & Hygiene Scan

### 3.1 Independent `#print axioms` Across All 52 Exported Declarations
Ran `/tmp/ffamv/axioms_all.lean` (importing `FkBridge` from `/tmp/ffamv`) via `run_low_lean_candidate_v3.sh 400` (`rc = 0`, 0 errors/warnings).

- **All 42 exported lemmas/theorems in `FkDisproof.lean`:**
  - Zero axioms (`does not depend on any axioms`): `fkAdjBool_symm`, `fkAdjBool_self`, `fk_adj_iff`, `fk3_maxDeg_bool`, `fk3_deg_attained`, `fk3_strongPairs_bool`, `fk3_c6_free_bool`, `fk4_maxDeg_bool`, `fk4_deg_attained`, `fk4_strongPairs_bool`, `fk4_c8_free_bool`, `fk5_maxDeg_bool`, `fk5_deg_attained`, `fk5_strongPairs_bool`.
  - `[propext, Quot.sound]` only (no `Classical.choice`): `mem_fkPairsList_iff`, `fkPairsList_nodup`, `fkEdgesList_nodup`, `fkEdges_card_eq`, `mem_fkEdges_val_iff`, `hasCycleBool_false_imp`, `fk3_card_edges`, `fk3_maxDeg`, `fk3_strongClique`, `fk3_c6_free`, `fk3_refutes_conj7`, `fk4_card_edges`, `fk4_maxDeg`, `fk4_strongClique`, `fk4_c8_free`, `fk4_refutes_conj7`, `fk5_card_edges`, `fk5_maxDeg`, `fk5_strongClique`, `fk5_refutes_conj7`, `fk_card_edges`, `fk_maxDeg`, `fk_deg_attained`, `fk_strongClique`, `fk_cge_free`, `fk_c2k_free`, `fk_refutes_conj7`, `fk_conj7_gap_all_k_ge_3`.
- **All 10 exported theorems in `FkBridge.lean`:**
  - `[propext, Classical.choice, Quot.sound]` only: `finDeg_eq_degree`, `maxDegreeLe_iff_forall_degree_le`, `maxDegreeLe_iff_maxDegree_le`, `fk_maxDegree_eq`, `fk_mem_edgeSet_iff`, `strongAdj_iff_lineGraph_edist_le_two`, `isStrongClique_iff_mathlib`, `hasCycle_iff_exists_walk_isCycle`, `fk_no_cycle_ge_2k_mathlib`, `fk_conj7_gap_mathlib`.
- **Result:** Every exported theorem is strictly within `{propext, Classical.choice, Quot.sound}`. No `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms appear anywhere.

### 3.2 Hygiene Grep
Ran both word-boundary Python scan and strict substring `grep -rnE` over `/workspace/research/STRC6/ffam/src/` for `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern`, `opaque`, `unsafe`, `ofReduceBool`, `trustCompiler`, `lcProof`, `sorryAx`, `csimp`, `partial`, `init_fn`, `local instance`, `set_option`, `macro`, `elab`, `syntax`, `notation`, `#eval`, `debug`.
- **Code matches for banned tokens:** **0** (only matches for `sorry`/`native_decide`/`axiom` are inside header/doc comments at `FkDisproof.lean` L14 & L1346 and in the `#print axioms` commands at the bottom of both files).
- **`set_option` matches:** only `set_option Elab.async false` in both files (identical to `v2_Gk/`).
- **Imports:** targeted Mathlib imports only (no bare `import Mathlib`).

---

## 4. Statement Fidelity & Proof Audit (vs. Mathlib & `v2_Gk/`)

### 4.1 Audited Exported Statement (`STRC6.fk_conj7_gap_mathlib`)
Checked exact elaborated types and printed the underlying Mathlib constants in `/tmp/ffamv/fidelity_check.lean`:
- `SimpleGraph.maxDegree`: `WithBot.unbotD 0 (Finset.image (fun v => G.degree v) Finset.univ).max`
- `SimpleGraph.degree`: `(G.neighborFinset v).card`
- `SimpleGraph.lineGraph`: `SimpleGraph ↑G.edgeSet` with `Adj e₁ e₂ := e₁ ≠ e₂ ∧ (↑↑e₁ ∩ ↑↑e₂).Nonempty`
- `SimpleGraph.edist`: `⨅ w, ↑w.length : ℕ∞` (extended distance, so unreachable edges have `edist = ⊤`, NOT `0` — avoids the `SimpleGraph.dist` disconnected-0 pitfall)
- `SimpleGraph.Walk.IsCycle`: `IsCircuit` (`edges.Nodup`, `ne_nil`) + `support.tail.Nodup`
- `STRC6.IsStrongCliqueMathlib G C T`: `T ≤ C.card ∧ (∀ e ∈ C, e ∈ G.edgeSet) ∧ ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2`

### 4.2 Non-Vacuity, Exact Arithmetic & No Weakening
- **Nonempty vertex set:** For `k ≥ 3`, `5 * k - 7 ≥ 8 > 0`, so `Fin (5 * k - 7)` is nonempty.
- **Exact maximum degree:** `G.maxDegree = 2 * k - 2` (`≥ 4 > 0`), proved via both upper bound `fk_maxDeg` and explicit attainment `fk_deg_attained` at vertex `0`.
- **Cycle-freeness (stronger than `C_{2k}`-free):** States BOTH `¬ ∃ u p, p.IsCycle ∧ 2 * k ≤ p.length` (no cycle of length `≥ 2k`) AND `¬ ∃ u p, p.IsCycle ∧ p.length = 2 * k`.
- **Strong clique of all `2k^2 - 2k - 1` edges:** `∀ e, e ∈ C ↔ e ∈ G.edgeSet`, `IsStrongCliqueMathlib G C (2 * k ^ 2 - 2 * k - 1)`, and `C.card = 2 * k ^ 2 - 2 * k - 1`. Every edge in `C` is an undirected simple-graph edge in `G.edgeSet` (no loops, no multiedges), and every pair in `C` has `G.lineGraph.edist ≤ 2`.
- **No `ℕ`-subtraction (monus) truncation bugs:** For every `k ≥ 3`, all subtractions in `5 * k - 7`, `2 * k - 2`, `2 * k ^ 2 - 2 * k - 1`, `2 * k - 1`, `(2 * k - 2) - k + 1` (left-associatively `((2k - 2) - k) + 1 = k - 1`), `k - 2`, `2 * k ^ 2 - 3 * k + 2`, and `k - 3` are non-underflowing.
- **Kernel-checked independent specification (`/tmp/ffamv/fidelity_check.lean`, `rc = 0`):** Proved directly from `STRC6.fk_conj7_gap_mathlib` (using only `[propext, Classical.choice, Quot.sound]`) that for every `k ≥ 3`, there exist a nonempty finite type `V` with `Fintype.card V = 5 * k - 7`, a `SimpleGraph V`, and a `Finset (Sym2 V)` `C` with `G.maxDegree = 2 * k - 2`, `∀ v, G.degree v ≤ 2 * k - 2`, `∃ v, G.degree v = 2 * k - 2`, `∀ u (p : G.Walk u u), p.IsCycle → p.length < 2 * k`, `∀ e ∈ C, e ∈ G.edgeSet`, pairwise `G.lineGraph.edist ≤ 2`, exact integer edge count `(C.card : ℤ) = 2 * k^2 - 2 * k - 1`, and exact integer excess `(C.card : ℤ) - (2 * k - 1) * (k - 1) = k - 2`.

### 4.3 Comparison with Verified Part A (`STRC6/v2_Gk/`)
Diffing `v2_Gk/GkBridge.lean` against `ffam/src/FkBridge.lean` confirms the Mathlib bridge lemmas (`finDeg_eq_degree`, `maxDegreeLe_iff_*`, `strongAdj_iff_lineGraph_edist_le_two`, `isStrongClique_iff_mathlib`, `hasCycle_iff_exists_walk_isCycle`) are identical in statement and proof, while `FkBridge.lean` strengthens the top-level theorem by also certifying `∀ L ≥ 2k` cycle-freeness, `C = G.edgeSet`, exact cardinality, and both `+(k - 2)` over `(2k - 1)(k - 1)` and `+(k - 3)` over `G_k`.

### 4.4 Construction & Proof Walkthrough (`FkDisproof.lean`)
- `fkAdjOrd` faithfully encodes `CANDIDATE_F.md`: `W = {0, 1}` (`K_2`), `A = {2..k}` (independent, complete to `W` and `X`), `X = {k+1..3k-4}` (independent, complete to `A`), `L₀ = {3k-3..4k-6}` (`k-2` leaves at `0`), `L₁ = {4k-5..5k-8}` (`k-2` leaves at `1`).
- Note on `k = 5` `C_{10}` concrete check: `BUILD_REPORT.md` transparently notes `hasCycleBool 18 10 (fkAdjBool 5) = false` was omitted due to `maxHeartbeats` timeout; this is purely an auxiliary concrete certificate, as `fk_cge_free` / `fk_c2k_free` / `fk_no_cycle_ge_2k_mathlib` prove cycle-freeness for all `k ≥ 3` (including `k = 5`).

---

## 5. Tamper Tests (`/tmp/ffamv/tamper/`)

All tamper copies were placed in `/tmp/ffamv/tamper/` and compiled via `run_low_lean_candidate_v3.sh` (`LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/ffamv"`). Every tamper test was caught cleanly:

| ID | Mutation | Runner `rc` | Observed Failure / Detection |
|---|---|---:|---|
| **T1** (size) | `T1_size_bridge.lean`: changed `C.card = 2 * k ^ 2 - 2 * k - 1` to `C.card = 2 * k ^ 2 - 2 * k` in `fk_conj7_gap_mathlib` | **1** | Type mismatch at L358: `h1` has type `(fkEdges k).card = 2 * k ^ 2 - 2 * k - 1`, expected `2 * k ^ 2 - 2 * k`. |
| **T2a** (adjacency, delete) | `T2a_adj_dropW.lean`: changed `if b < 2 then true` to `false` in `fkAdjOrd` (removes the `W`-edge `(0, 1)`) | **1** | **47 errors**: `decide` refuted `(fkPairsList 3).length = 11`, `finDeg (Fk 3) 0 = 4`, `checkAllStrongPairs ... = true`, plus `k = 4, 5` certificates and symbolic proofs (`fk_card_edges`, `fk_degree_W`, etc.). |
| **T2b** (adjacency, add) | `T2b_adj_add1X.lean`: changed `2 ≤ a && a < k + 1` to `1 ≤ a && a < k + 1` in `fkAdjOrd` (adds edges between `1 ∈ W` and `X`) | **1** | **20 errors**: `decide` refuted `(fkPairsList 3).length = 11`, `maxDeg ≤ 4`, `hasCycleBool 8 6 = false` (creates a `C_6`), `hasCycleBool 13 8 = false` (creates a `C_8`), plus symbolic proofs (`fk_card_edges`, `fk_degree_W`, `fk_degree_X`, `fk_wx_adj_imp_W`, etc.). |
| **T3** (`sorry`) | `T3_sorry_bridge.lean`: replaced body of `fk_conj7_gap_mathlib` with `sorry` | **0** (default) / **1** (`-D warningAsError=true`) | Emitted `warning: declaration uses 'sorry'` at L340; `#print axioms` immediately flagged `sorryAx` (`[propext, sorryAx, Classical.choice, Quot.sound]`); failed with `rc = 1` under `-D warningAsError=true`; caught by hygiene grep. |

---

## 6. Independent Python Re-Check (`k = 3..6`)

Wrote and ran an independent verification script `/tmp/ffamv/indep_check_F.py` (separate from `check_F.py`) that:
1. Constructs `F_k` directly from Lean's `fkAdjOrd(k, a, b)` on `{0, ..., 5k - 8}` and asserts exact edge-set equality with the abstract partition specification in `CANDIDATE_F.md`.
2. Checks exact vertex count `5k - 7`, edge count `2k^2 - 2k - 1`, and full degree distribution (`k + 1` vertices of degree `2k - 2`, `2k - 4` vertices of degree `k - 1`, `2k - 4` leaves of degree `1`).
3. Builds the explicit line graph `L(F_k)` and runs all-pairs BFS to verify `diam(L(F_k)) = 2` with `0` unreachable pairs.
4. Computes the complete set of all simple cycle lengths via TWO independent exhaustive algorithms: (a) raw canonical-start DFS over ALL `5k - 7` vertices (no leaf-pruning assumption), and (b) exact bitmask DP over the degree-`≥ 2` core. Both agreed identically on every `k`:

| `k` | `|V|` | `|E|` | `Δ` | Degree Distribution | `diam(L(F_k))` | Unreachable Pairs | Exact Cycle Lengths (DFS = DP) | Longest Cycle `< 2k` | Conj `(2k-1)(k-1)` | `G_k` | Gap vs Conj | Gap vs `G_k` |
|---:|---:|---:|---:|---|---:|---:|---|---:|---:|---:|---:|---:|
| 3 | 8 | 11 | 4 | `{1: 2, 2: 2, 4: 4}` | 2 | 0 | `[3, 4, 5]` | `5 < 6` | 10 | 11 | `+1` | `+0` |
| 4 | 13 | 23 | 6 | `{1: 4, 3: 4, 6: 5}` | 2 | 0 | `[3, 4, 5, 6, 7]` | `7 < 8` | 21 | 22 | `+2` | `+1` |
| 5 | 18 | 39 | 8 | `{1: 6, 4: 6, 8: 6}` | 2 | 0 | `[3, 4, 5, 6, 7, 8, 9]` | `9 < 10` | 36 | 37 | `+3` | `+2` |
| 6 | 23 | 59 | 10 | `{1: 8, 5: 8, 10: 7}` | 2 | 0 | `[3, 4, 5, 6, 7, 8, 9, 10, 11]` | `11 < 12` | 55 | 56 | `+4` | `+3` |

All values agree identically with [check_F.out](file:///workspace/research/STRC6/ffam/check_F.out) and the Lean theorems.

---

## 7. Read-Only & Rule Compliance Check

- All input files in `/workspace/research/STRC6/ffam/` remain untouched (`sha256sum -c HASHES.sha256` and `sha256sum -c SHA256SUMS` pass).
- Only `/workspace/research/STRC6/ffam/VERIFY.md` (+ `VERIFY.md.sha256`) and `/tmp/ffamv/` were created/written.
- `/tmp/ffam_lean` was never used in `LEAN_PATH` or modified.
- Every Lean invocation went directly through `/workspace/research/STRC6/run_low_lean_candidate_v3.sh` (0 memory-gate `rc = 75` retries needed; 0 OOM `rc = 137` kills).

Verdict: PASS
