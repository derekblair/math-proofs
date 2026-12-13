# Independent Adversarial Peer Review of PR #244 (`STRC6/k4d12`)

- **Target:** `STRC6/k4d12` — $C_8$-free strong cliques ($k = 4$, $\Delta \ge 12$, bound $7(\Delta - 3)$), unconditional Lean 4 formalization (`K4D12.*`, 35 modules).
- **Reviewer:** Fresh independent session (Gemini 4 Neon, XHigh).
- **Date:** 2026-12-03.
- **Scope & methodology:** Read-only code, proof, audit, and build-artifact inspection across `k4d12/`, plus directly imported modules in `kglow/`, `kgen/src/KGen/`, and `k4d13/src/K4D13/`. Independent Python cross-checks written from scratch under `/tmp/nrev244` (`verify_all.py`, `verify_hygiene_and_regen.py`, executed with `nice -n 19`, `timeout 600`, `ulimit -v 1500000`). No `lean`/`lake` invocations were run.

## Executive Summary

- **Statement Fidelity:** **PASS.** The headline theorem `K4D12.c8free_strongClique_le_d12` (`k4d12/src/K4D12/Main.lean:23-33`), along with its `maxDegree` (`Main.lean:54-63`) and `Fin N` (`Main.lean:67-77`) specializations, states the headline claim verbatim in pure Mathlib definitions with universe-polymorphic `V`, exact range `12 ≤ Δ`, exact bound `7 * (Δ - 3)`, and anti-vacuity/sharpness witnesses for all `Δ ≥ 12` (`k4d12/src/K4D12/Sanity_D12.lean:20-51`).
- **Mathematics:** **PASS.** Every one of the 36 `(|U|, T)` cells with `|U| + T ≤ 7` at `Δ = 12` closes unconditionally; every integer inequality, Wall-2 arithmetic case, and small-graph lemma (`Ex9_27`, `L7P6`, `L7AH`, `L7Gen`, `Cell43`, `Star5`, `W2aCyc`, `W2Special`) was independently verified by hand and by independent Python enumeration; zero hidden `Δ ≥ 13` hypotheses exist anywhere on the `Δ = 12` path.
- **Lean Hygiene, Memory & Replay:** **PASS.** Zero `sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`, `partial`, `opaque`, `extern`, `implemented_by`, `decide +kernel`, `ofReduceBool`, `trustCompiler`, or `skipKernelTC` across all 35 modules; `audit/axioms.out` (generated after the final source edit) confirms standard axioms `[propext, Classical.choice, Quot.sound]` only; all 2,172 non-comment `decide` lines (3,783 invocations) operate strictly on concrete finite `Fin`/`ℕ`/`ℤ`/`List` data (zero `decide` over graphs); all 35 final modules compile under the 1000 MiB cap (build peak `913.8 MiB` `PassMax` / `911.2 MiB` `VmHWM` on `K4D12.Wall2_Case2_D12`); all 35 `.olean` hashes match bit-for-bit between `OLEAN_HASHES_build.sha256` and `OLEAN_HASHES_replay.sha256`; all 21 generated Lean outputs match their Python generators byte-for-byte; all 14 negative tampers failed and both `sorry`-injection tampers propagated `sorryAx` to `K4D12.c8free_strongClique_le_d12`.
- **Findings tally:** **0 BLOCKING**, **0 MAJOR**, **6 MINOR** (all documentation, reporting, or replay-ergonomics polish items; none affects mathematical soundness or Lean kernel verification).
- **Verdict:** **ACCEPT** (see §6).

---

## 1. Statement Fidelity Audit

### 1.1 Headline Theorems (`k4d12/src/K4D12/Main.lean`)

Inspected `k4d12/src/K4D12/Main.lean:23-78`, `k4d12/audit/AuditTypes.lean:5-24`, and `k4d12/audit/types.out:1-36`:

- **`K4D12.c8free_strongClique_le_d12`** (`Main.lean:23-33`, `types.out:1-10`):
  - `{V : Type*} [Fintype V]`: universe-polymorphic (`Type u_1`), finite vertex type; does **not** require `[Nonempty V]` or `[DecidableEq V]` (internally binds `Classical.decEq V` at `Main.lean:39`).
  - `(G : SimpleGraph V) [DecidableRel G.Adj]`: standard Mathlib `SimpleGraph`; `DecidableRel G.Adj` is the standard Mathlib requirement for `G.maxDegree`.
  - `{Δ : ℕ} (hΔ : 12 ≤ Δ) (hmax : G.maxDegree ≤ Δ)`: exact hypothesis `Δ ≥ 12` and maximum degree `≤ Δ`. Handles graphs with `G.maxDegree < 12` (including empty graphs) without restriction.
  - `(hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)`: pure Mathlib `SimpleGraph.Walk.IsCycle` of length `8` ($C_8$-free).
  - `(C : Finset (Sym2 V)) (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)`: `C ⊆ E(G)`.
  - `(hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)`: pure Mathlib `SimpleGraph.lineGraph` extended distance `≤ 2` (in `ℕ∞`, excluding `⊤` and `≥ 3`). Faithfully equivalent to pairwise sharing a vertex or being joined by a `G`-edge, verified in `kgen/src/KGen/CCKP43M/Defs_A.lean:30-36, 83-117` (`strongAdj_iff_lineGraph_edist_le_two`).
  - Conclusion: `C.card ≤ 7 * (Δ - 3)`. For `12 ≤ Δ`, `Δ - 3 ≥ 9` (no `ℕ`-subtraction truncation); at `Δ = 12`, `7 * (12 - 3) = 63`.
- **Specializations:**
  - `K4D12.c8free_strongClique_le_maxDegree_d12` (`Main.lean:54-64`, `types.out:11-19`): specializes `Δ = G.maxDegree`, `hmax = le_rfl`, hypothesis `12 ≤ G.maxDegree`.
  - `K4D12.c8free_strongClique_le_fin_d12` (`Main.lean:67-78`, `types.out:20-28`): specializes `V = Fin N`.

### 1.2 Anti-Vacuity and Sharpness (`k4d12/src/K4D12/Sanity_D12.lean`)

- `K4D12.hairyKDelta_attains_d12` (`Sanity_D12.lean:20-31`, `types.out:32-36`): for every `Δ ≥ 12`, uses `KGLow.hairyKDelta_sharp 4 Δ` (`kglow/src/KGLow/Sanity_HairyK.lean:183-292`, which requires only `3 ≤ k` and `2*k - 1 ≤ Δ`, i.e., `7 ≤ Δ`) to instantiate `c8free_strongClique_le_maxDegree_d12` directly on `hairyKDelta 4 Δ` ($K_7$ core with $\Delta - 6$ pendant leaves per core vertex), proving `edgeFinset.card = 7 * (Δ - 3)` and `maxDegree = Δ`.
- `K4D12.boundary_k4_d12` (`Sanity_D12.lean:34-38`, `types.out:29-31`): concrete sharpness witness at `Δ = 12` (`63` edges, `maxDegree = 12`).
- `K4D12.empty_graph_nonvacuity_d12` (`Sanity_D12.lean:41-51`): instantiates `c8free_strongClique_le_fin_d12` on `⊥ : SimpleGraph (Fin 0)` for all `12 ≤ Δ`.
- `audit/AuditTypes.lean:13-24` restates the headline in plain Mathlib (`example ... := K4D12.c8free_strongClique_le_d12 ...`) and compiles cleanly (`audit/types.out`).
- Stability and uniqueness at `Δ = 12` are explicitly declared out of scope (`PROOF_K4D12.md:8-9, 235-236`, `PLAN_K4D12.md:18, 51`, `CRITIQUE_K4D12.md:36, 52-53`) and not claimed.

---

## 2. Mathematical Audit

### 2.1 Complete 36-Cell Matrix at $\Delta = 12$ (`|U| + T ≤ 7`, target `|C| ≤ 63`)

By `KGen.tutte_berge_exists_strongClique` (`kgen/src/KGen/UnifiedAccounting.lean:292-299`, invoking `KGen.tutte_berge_exists` and `KGen.matchingNumber_le_two_k_sub_one` via `CCKP43M` for `k = 4 ≥ 3`), there exists `U : Finset V` with `|U| + T ≤ 7`, where `T = compHalfSum (edgeInducedGraph G C hC_sub) U`. There are $\sum_{s=0}^{7}(s+1) = 36$ integer pairs $(|U|, T)$ with $|U| + T \le 7$.

Independently recomputed `hCPW(4, t)` (`kglow/src/KGLow/CliquePaddedWoodall_Core.lean:24-28`) and `h_D12(t)` (`k4d12/src/K4D12/Wall1_D12.lean:20-29`):

| $t$ | $0$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `hCPW 4 t` | 0 | 3 | 10 | 21 | 32 | 39 | 42 | 56 |
| `h_D13 t` | 0 | 3 | 10 | 21 | 29 | 39 | 42 | 56 |
| `h_D12 t` | 0 | 3 | 10 | 21 | **27** | 39 | 42 | 56 |

- **Superadditivity:** Verified independently for all $a, b \ge 0$ with $a + b \le 7$ (`h_D12 a + h_D12 b ≤ h_D12 (a + b)`), matching `Wall1_D12.lean:32-36`.
- **Justification of `h_D12`:** $t \le 3$ from $\binom{2t+1}{2} \in \{0, 3, 10, 21\}$ (`Wall1_D12.lean:47-53`); $t = 4$ ($|W| \le 9$) from `Ex9_27.c8free_n_le_9_edges_le_27` (`Wall1_D12.lean:54-55`); $t \in \{5, 6, 7\}$ from `KGLow.card_edges_le_hCPW_component` with `KGLow.woodall_thm4_c2kfree` (`Wall1_D12.lean:38-40, 56-59`).

Independent cell-by-cell verification of $12|U| + h_{12}(T)$ across all 36 cells:

| $T \backslash |U|$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | Lean Dispatch |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **0** | 0 | 12 | 24 | 36 | 48 | 60* | **72** | **84** | `Wall2_D12.smallT_refute_d12` (`|U|≤4`: naive; `|U|≥5`: NO-3T staircase; W2-b at `(d,b,j)=(0,2,1)`) |
| **1** | 3 | 15 | 27 | 39 | 51 | 63* | **75** | — | `Wall2_D12.smallT_refute_d12` (`|U|≤4`: naive; `|U|≥5`: NO-3T staircase) |
| **2** | 10 | 22 | 34 | 46 | 58 | **70** | — | — | `Wall2_D12.smallT_refute_d12` (`|U|≤4`: naive; `|U|=5`: NO-3T staircase + W2-a `w2a_refute`) |
| **3** | 21 | 33 | 45 | 57 | **69** | — | — | — | `Wall1_D12.wall1_T_eq_3_d12` (`|U|≤3`: ≤57; `|U|=4`: `e(H-U)≤15`→≤63, else `Cell43.cell43_bound`→≤61) |
| **4** | 27 | 39 | 51 | **63** (O1) | — | — | — | — | `Wall1_D12.wall1_T_ge_4_d12` (`12·3 + 27 = 63`, closed by `Ex9_27`) |
| **5** | 39 | 51 | **63** (tight) | — | — | — | — | — | `Wall1_D12.wall1_T_ge_4_d12` (`12·2 + 39 = 63`) |
| **6** | 42 | 54 | — | — | — | — | — | — | `Wall1_D12.wall1_T_ge_4_d12` (`12·1 + 42 = 54`) |
| **7** | 56 | — | — | — | — | — | — | — | `Wall1_D12.wall1_T_ge_4_d12` (`56`) |

*Note:* `(5, 0)` and `(5, 1)` have naive bounds `60` and `63 ≤ 63` even without Wall 2, but `Wall2_D12.smallT_refute_d12` refutes `|C| ≥ 64` uniformly across all 6 cells with `|U| ∈ {5, 6, 7}, T ≤ 2` (`d = 7 - |U| ∈ {0, 1, 2}, T ≤ d`). See MINOR-3.

### 2.2 Wall-2 Arithmetic and Integer Inequalities at $\Delta = 12$

Independently re-derived the NO-3T master inequality (`kglow/src/KGLow/No3T_Accounting.lean:188-270`) and subset-complement lower bound (`No3T_Accounting.lean:274-321`) at `k = 4, Δ = 12, δ = 0` (`|C| ≥ 64`):

- `baseZ 4 12 0 d = 24d - d(13 - d) - 2d(2d + 1) + 2 = -3d² + 9d + 2`:
  - `d = 0` (`|U| = 7, T = 0`): `baseZ = 2 > 0 = 0 · 6` (`Arith_D12.lean:19`, `Wall2_D12.lean:17-43`).
  - `d = 1` (`|U| = 6, T ≤ 1`): `baseZ = 8 > 5 = 1 · 5` (`Arith_D12.lean:20`, `Wall2_D12.lean:58-74`).
  - `d = 2` (`|U| = 5, T ≤ 2`): `baseZ = 8 = 8 = 2 · 4` (**W2-a equality**, dispatched directly to `W2Special.w2a_refute` at `Wall2_D12.lean:55-57`).
- `betaIZ 4 12 d j = 3 + d - 2j`, `betaIIZ 4 12 d = 1 + d`, `betaStarZ = max(betaIZ, betaIIZ)`, `lowerZ 4 12 0 d b j = 2 · betaStarZ · (b + j) + baseZ 4 12 0 d`:
  - **Nat-to-Int truncation check (`Wall2_Case2L_D12.lean:17-24`, `case2_mstar_le_d12`):** At `Δ = 12`, `Δ - 2*4 + 2 = 6 ≥ 0`, so whenever `Δ - 4 - 2j = 8 - 2j` truncates to `0` in `ℕ` (i.e., `j ≥ 4`), `max 6 0 = 6 = max 6 (8 - 2j)` in `ℤ`. Verified valid for all `j : ℕ`.
  - **Case 2a (`b ≥ 1`, `m = 7 - d - b ≤ 2`, `0 ≤ j ≤ m`):** Checked all valid `(d, b, j)` triples independently: `min lowerZ = 14 ≥ 3 > 2 ≥ |S*|( |S*| - 1 )` (`Arith_D12.lean:27-33`, `Wall2_Case2_D12.lean:17-32`).
  - **Case 2b (`b ≥ 1`, `m = 7 - d - b ≥ 3`, `0 ≤ j ≤ m`):** Checked all valid `(d, b, j)` triples independently (both using the Lean `d(2d+1)` bound and the exact `T(2T+1)` bound): strictly `(d + b)(6 - d - b) < lowerZ` for **every** valid triple **except** `(d, b, j) = (0, 2, 1)` (`|U| = 7, T = 0, m = 5, |S*| = 4`), where `lowerZ = 8 = (0 + 2)(6 - 2)` (**W2-b equality**, `Arith_D12.lean:23-24, 36-42`, dispatched to `W2Special.w2b_refute` at `Wall2_Case2_D12.lean:68-84`).

### 2.3 Audit for Hidden $\Delta \ge 13$ Hypotheses in Reused Lemmas

Checked every theorem imported from `K4D13`, `KGLow`, and `KGen` along the `Δ = 12` execution path:

| Imported Theorem | Source `file:line` | Actual `Δ` / `k` Hypothesis | Used at `Δ = 12` |
|---|---|---|---|
| `K4D13.c8free_strongClique_le_d13` | `k4d13/src/K4D13/Main.lean:22-32` | `13 ≤ Δ` | **Only** in `13 ≤ Δ` branch (`K4D12/Main.lean:34-35`) |
| `K4D13.c2k_of_staircase_simpleCycle_2k_low` | `k4d13/src/K4D13/Staircase_Realize_Low.lean:42-50` | `3 ≤ k`, `2 * k ≤ Δ` (`8 ≤ 12`) | `W2Special.lean:36, 47` |
| `K4D13.card_Cin_add_Ccross_eq_hit`, `card_cross_eq_sum_extNbrs` | `k4d13/src/K4D13/T3_K47.lean:20-86` | None (pure `Finset` identities) | `W2Special.lean:138-139` |
| `KGLow.no3T_master_ineq`, `no3T_subset_compl_bound` | `kglow/src/KGLow/No3T_Accounting.lean:188-321` | `3 ≤ k`, `k ≤ Δ` (`4 ≤ 12`) | `Wall2_D12.lean:36, 63`, `Wall2_Case2L_D12.lean:65` |
| `KGLow.exists_simpleCycle_2k_of_strict_avg` | `kglow/src/KGLow/Staircase_Ham.lean:21-27` | `3 ≤ k`, `3 ≤ m ≤ 2k - 1` (no `Δ`) | `W2Special.lean:34` |
| `KGLow.card_edges_le_hCPW_component`, `woodall_thm4_c2kfree` | `kglow/src/KGLow/CliquePaddedWoodall.lean:203-206`, `Woodall_Thm4.lean:333-337` | `3 ≤ k` (no `Δ`) | `Wall1_D12.lean:39, 56` |
| `KGLow.dirac_two_connected_cycle` | `kglow/src/KGLow/Woodall_Dirac.lean:49-52` | `IsTwoConnected F`, `2 ≤ s` (no `Δ`) | `Ex9_27.lean:96` |
| `KGLow.hairyKDelta_sharp` | `kglow/src/KGLow/Sanity_HairyK.lean:183-191` | `3 ≤ k`, `2 * k - 1 ≤ Δ` (`7 ≤ Δ`) | `Sanity_D12.lean:24` |
| `KGen.tutte_berge_exists_strongClique`, `card_edgeFinset_le_of_decomp` | `kgen/src/KGen/UnifiedAccounting.lean:292-360` | `3 ≤ k` / arbitrary `Δ` | `Main.lean:45`, `Wall2_D12.lean:86` |

**Result:** Zero hidden `Δ ≥ 13` hypotheses anywhere in the `Δ = 12` proof.

### 2.4 Small-Graph Facts and Proofs

1. **O1 — Lemma 2.1 (`K4D12/Ex9_27.lean:18-265`, `PROOF_K4D12.md:36-49`):**
   - `d8` (`Ex9_27.lean:80-100`): An 8-vertex graph with `δ ≥ 4` is 2-connected via `common_nbr` (`Ex9_27.lean:39-77`, since for `|E| ≤ 1`, disjoint `N(a) \ E` and `N(b) \ E` would require `2(4 - |E|) ≤ 8 - |E| - 2`, impossible for `|E| ∈ {0, 1}`), so `KGLow.dirac_two_connected_cycle` with `s = 4` yields a cycle of length `≥ min 8 8 = 8`, hence `= 8`.
   - `l8` (`Ex9_27.lean:184-217`): An 8-vertex graph with `≥ 24` edges contains a `C_8` (either `δ ≥ 4` → `d8`, or some `y` has `deg(y) ≤ 3`, forcing `F - y = K_7` via `adj_of_full` and `deg(y) ≥ 3 ≥ 2`, giving a `C_8` via `path_in_clique` + `c8_of_path7`). Independently verified over all 24,158 labeled 8-vertex graphs with `≥ 24` edges (and confirmed 0 $C_8$-free 8-vertex graphs at 23 edges).
   - `c8free_n_le_9_edges_le_27` (`Ex9_27.lean:235-264`): On `n ≤ 9` vertices with `≥ 28` edges, `n ∈ {8, 9}` (since $\binom{7}{2} = 21$); `n = 8` → `l8`; `n = 9` → either `∃ x, deg(x) ≤ 4` so `K - x` has `≥ 24` edges (`l8`), or `δ ≥ 5` so `K - x` has `δ ≥ 4` (`d8`). Airtight.

2. **O2 — Lemma 7A & Proposition 3.1 (`L7Base`, `L7P6*`, `L7AH*`, `L7Gen`, `Cell43`):**
   - Independently verified Lemma 7A via bitmask DP over all `27,896 = ∑_{m=0}^5 C(21, m)` labeled 7-vertex graphs with `≥ 16` edges:
     - Exact `42` pendant graphs (`K_6 + pendant`, `e = 16`, degree sequence `[1,5,5,5,5,5,6]`), for which the unique pair lacking a 6-vertex path is `{v, c}`.
     - Exact `1,827` non-Hamilton-connected graphs at 16 edges and `105` at 17 edges; all graphs with `≥ 18` edges are Hamilton-connected (matching `CRITIQUE_K4D12.md:13`).
     - Exact Lean normal forms (`p6_fin7` hypothesis: `0` has neighbor `≠ 1` and `1` has neighbor `≠ 0`; `ah_fin7` hypothesis: `δ ≥ 2`) hold over all 27,896 graphs with zero counterexamples.
   - Verified `L7Base.miss6` (`L7Base.lean:34-69`), `L7Gen.lemma7A_P6`, `lemma7A_AH`, `cover_ge_four`, `pend_clique` (`L7Gen.lean:74-211`), and `Cell43.no_outer_np`, `outer_big`, `two_big`, `cell43_bound` (`Cell43.lean:134-440`).
   - Note that `Cell43.cell43_bound` cleanly avoids even needing `H₀ = J` in the pendant branch: `v` having `≤ 1` neighbor in `G[K]` immediately gives `≤ 1` neighbor in `H₀ = C[K]` (`Cell43.lean:404-406`), so `pend_clique` applied directly to `H₀` proves `K' = K \ {v}` is a `K_6` of `C`-edges; `outer_big` and `two_big` bound `|C_out| ≤ deg_G(β) ≤ 12`, and `|C_{UK}| ≤ |U|·|K| = 28`, yielding `|C| ≤ |C avoiding U| + 40 ≤ 21 + 40 = 61 ≤ 63`.
   - Independently verified all 7+1 residual witnesses (R1–R7, E) and 4 residual witnesses (A1–A4) in `PROOF_K4D12.md:170-196`. However, note that §3A does **not** prove by hand that R1–R7, E, A1–A4 exhaust all residual `|M| = 5` cases (relying on `checks/lemma7a_hand.py` at `PROOF_K4D12.md:181-183, 197-198`, contrary to `PROOF_K4D12.md:234`; see MINOR-1). The Lean proof does not use §3A and is completely self-contained.

3. **O3 — Lemma 4.1 (`Star5*`) and Wall-2 Equality Cases (`W2aCyc`, `W2Special`):**
   - Independently verified Lemma 4.1 over all $2^{10} = 1,024$ labeled graphs on 5 vertices: among graphs with `≥ 4` edges, the **only** ones avoiding weight-8 `{1,2}`-weighted simple cycles of length `L ∈ {3, 4, 5}` are the exact `5` labeled copies of `K_{1,4}`. Also independently verified all 9 non-star witness Hamilton cycles in `PROOF_K4D12.md:215-225`.
   - Verified `W2Special.w2b_refute` (`W2Special.lean:90-120`): `|F[S*]| ≥ 4` with `u 4 ∉ S*` and `|F[S]| ≤ 4` (else `stair_contra`) forces `F[S*] = F[S]`, so `u 4` is isolated in `F[S]`, contradicting `star5`'s `K_{1,4}` alternative.
   - Verified `W2Special.w2a_refute` (`W2Special.lean:123-237`): direct `C_in`/`C_cross`/`C_out` accounting (`|C_out| ≤ h_D12(T) ≤ 10`, `|C_cross| + 2|E(G[U])| + ∑ slackE = 60`, `|E(G[U])| + |F| = 10`, `|C_in| ≤ |E(G[U])|`, `|F| ≤ 4` via `stair_contra`) combined with `64 ≤ |C|` forces `|F| = 4`, `∑ slackE = 0`, `|E(G[U])| = 6`, and `C_in = E(G[U])`. Then `star5` yields `F = K_{1,4}` at `u z`, so `Q = U \ {u z}` is a `K_4` of `C`-edges, `degInU(u z) = 0`, `slackE(u z) = 0`, hence `|extNbrs C U (u z)| = 12 ≥ 3`. Three external `C`-neighbors `w₁, w₂, w₃` of `u z` each cover every edge of `Q` (`cover_of_strong`), and `W2aCyc.w2a_c8` (`W2aCyc.lean:258-278`) constructs the 8-cycle `z - w₁ - q_a - q_b - q_c - w₂ - q_d - w₃ - z` via `pick4` (111 leaves). Airtight.

---

## 3. Lean Hygiene, Memory, and Replay Audit

### 3.1 Hygiene & Axiom Scan (`k4d12/src/K4D12/*.lean`, `k4d12/audit/*`)

Independently scanned all 35 `.lean` files in `k4d12/src/K4D12/` (`/tmp/nrev244/verify_hygiene_and_regen.py`):

- **Forbidden constructs:** `0` occurrences across all 35 files of `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `partial`, `opaque`, `implemented_by`, `@[extern`, `decide +kernel`, `ofReduceBool`, `trustCompiler`, `debug.skipKernelTC`. Matches `k4d12/audit/hygiene.out:1-11`.
- **`set_option` lines:** Only benign linter suppressions (`linter.unusedVariables false` in the 18 generated `L7P6*`/`L7AH*` files; `linter.unusedTactic false`, `linter.unreachableTactic false`, `linter.unusedSectionVars false` in `Cell43.lean:18-19, 23`) to avoid embedding absolute paths from lint logs into `.olean` files. Zero kernel/elaborator soundness options.
- **Standard axioms only:** `k4d12/audit/axioms.out:4-20` (timestamp `2026-11-30 18:58:07`, strictly *after* the latest `.lean` mtime `18:56:28` on `Cell43.lean` and cold replay completion `18:58:00`) reports exactly `[propext, Classical.choice, Quot.sound]` for all 17 checked theorems, including `K4D12.c8free_strongClique_le_d12`, `_maxDegree_d12`, `_fin_d12`, `hairyKDelta_attains_d12`, `boundary_k4_d12`, `empty_graph_nonvacuity_d12`, and every intermediate pillar (`c8free_n_le_9_edges_le_27`, `lemma7A_P6`, `lemma7A_AH`, `cell43_bound`, `star5`, `w2a_c8`, `w2a_refute`, `w2b_refute`, `wall1_T_ge_4_d12`, `wall1_T_eq_3_d12`, `smallT_refute_d12`).
- **Exhaustive `decide` audit (zero `decide` over graphs):** Classified all `2,172` non-comment lines containing `decide` (`3,783` invocations) across all 35 files:
  - `L7P6_00..07.lean` (394 path `Nodup` + `miss6` concrete `Fin 7` tuples) and `L7AH_00..07.lean` (485 `Fin 7` bounds/inequalities/`Nodup` + `miss6` tuples; `959` total `miss6` calls across L7): strictly concrete `Fin 7` / `List (Fin 7)` / `Sym2 (Fin 7)` data; graph adjacency bits are split via `by_cases`, never `decide`.
  - `Star5_A.lean`, `Star5_B.lean`: `47` `few5` concrete `Fin 5` tuples + `122` `SimpleCycle` `3 ≤ L` & `Function.Injective ![...]` on `Fin 5`.
  - `W2aCyc.lean`: `50` `[a,b,c,d].Nodup` + `61` concrete `i ≠ j` on `Fin 4`.
  - Hand-written files (`54` lines total across `Arith_D12`, `Ex9_27`, `L7Base`, `L7Gen`, `Main`, `Sanity_D12`, `Star5Base`, `W2Special`, `Wall1_D12`, `Wall2_Case2L_D12`, `Wall2_Case2_D12`, `Wall2_D12`): strictly concrete `ℕ`/`ℤ`/`Fin 8` arithmetic (e.g., `3 ≤ 4`, `Nat.choose 7 2 = 21`, `h_D12` superadditivity on `Fin 8 × Fin 8`, `baseZ`/`lowerZ` evaluations at concrete integers).
  - **Result:** Zero `decide` over graphs anywhere in `K4D12`.
- **Generator determinism & leaf counts:** Re-ran `tools/gen_l7.py` (`p6`, `ah`), `tools/gen_star5.py` + `tools/split_star5.py`, and `tools/gen_pick4.py` into `/tmp/nrev244/regen` and diffed all 21 generated outputs (`L7P6`, `L7P6_00..07`, `L7AH`, `L7AH_00..07`, `Star5_A`, `Star5_B`, and `pick4` body in `W2aCyc.lean`) against `k4d12/src/K4D12/`: **0 diffs (byte-for-byte identical)**. Exact code leaf counts: `L7P6` = `875`, `L7AH` = `983`, `Star5` = `174` (`109 + 65`), `pick4` = `111`, matching `PROOF_K4D12.md:203, 230` and `W2aCyc.lean:9`.

### 3.2 Per-Module Memory Cap ($\le 1000\text{ MiB}$) and Measurement Method

- **Measurement mechanism:** `k4d12/tools/compile_k4d12.py:13, 190, 269-278, 345-347` invokes `lean_build.run_lean_once` (inspected in `kglow/tools/lean_build.py:110-288`), which forks an isolated child (`os.fork()`) per module compilation so `resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss` is strictly per-module, while polling `/proc/<lean_pid>/status` (`VmHWM`) and `/proc/<lean_pid>/smaps_rollup` (`Rss`, `Anonymous`, `File`) every `50 ms`, enforcing `PassMax = max(VmHWM, ru_maxrss) ≤ 1000 * 1024 KiB` (exiting with rc=2 on violation).
- **Results across all 35 final modules (`k4d12/BUILD_PROGRESS.md:83-118`):**
  - All 35 modules compiled with `rc = 0` and strictly under `1000 MiB` (and even under the `950 MiB` soft-split threshold in `PLAN_K4D12.md:20`).
  - Historical violations before splitting were cleanly caught and split: `L7P6` unsplit hit `1039.3 MiB` (`OVER_1000MIB`, `BUILD_PROGRESS.md:11`) → split into `L7P6_00..07` (`720.4–752.2 MiB`); `Star5` unsplit hit `957.6 MiB` (`BUILD_PROGRESS.md:46`) → split into `Star5_A` (`891.0 MiB`) & `Star5_B` (`856.8 MiB`); `Wall2_D12` unsplit hit `978.7 MiB` (`BUILD_PROGRESS.md:64`) → split into `Wall2_Case2L_D12` (`867.0 MiB`), `Wall2_Case2_D12` (`913.8 MiB`), `Wall2_D12` (`852.8 MiB`).
  - Final peak in `BUILD_PROGRESS.md:114` (`K4D12.Wall2_Case2_D12`): `VmHWM = 911.2 MiB`, `ru_maxrss = 913.8 MiB`, `PassMax = 913.8 MiB`. (Note minor `0.2 MiB` reporting discrepancy vs `913.6 MiB` in `PLAN_K4D12.md:51` and `CRITIQUE_K4D12.md:64`; see MINOR-4.)

### 3.3 Replay, Checksums, and Tamper Audit

- **Checksum manifests verified:** `PROOF_K4D12.md.sha256`, `PLAN_K4D12.md.sha256`, `CRITIQUE_K4D12.md.sha256`, and all 7 files in `CHECKS.sha256` passed `sha256sum -c`.
- **Module list & topological order:** `replay_modules.txt` lists all 35 modules in `k4d12/src/K4D12/*.lean` with zero missing/extra modules and strictly valid topological import order.
- **Cold-replay bit-for-bit parity:** `OLEAN_HASHES_build.sha256` and `OLEAN_HASHES_replay.sha256` contain the exact same 35 module paths and **identical SHA-256 digests on all 35 `.olean` files** (differing only in line order; see MINOR-5).
- **Tamper suite (`k4d12/audit/tamper.py`, `tamper.log`, `tamper_results.json`):** Verified all 14 tamper patterns match current `src/K4D12/*.lean` at the intended declarations; all 14 negative tampers (A–N: lowering `12 ≤ Δ` to `11 ≤ Δ`, tightening bound by `-1`, changing `C_8` to `C_9`, weakening `maxDegree` / `edist ≤ 2`, dropping `hC8` / `hmax`, tightening `h_D12 4`, `Ex9_27`, `Cell43`, `Star5`, `W2Special`, `L7Gen`) were `REJECTED` (`rc = 1`); both `sorry`-injection tampers (`S_sorry_star5`, `S_sorry_l7aP6`) compiled downstream cleanly and propagated `sorryAx` into `#print axioms K4D12.c8free_strongClique_le_d12` (`PROPAGATED`), confirming both generated pillars are load-bearing in the main proof term.
- **`replay.sh` review (`k4d12/replay.sh:1-27`):** Reproduces the documented 35-module cold build into a fresh `$OUT` directory, gated by `verify_upstream.py` (parity-checking all 72 upstream `.olean`s against `k4d13/OLEAN_HASHES_build.sha256`), `sched/memacct.py` (`effective_free >= 0`), and `compile_k4d12.py` (1000 MiB cap via `run_low_lean_candidate_v3.sh`). Relies on pre-built `/tmp/K4D13` oleans and `/tmp/mlp.txt` (explicitly documented at `replay.sh:2-3`, fail-closed via `verify_upstream.py`, though fragile across `/tmp` resets; see MINOR-5).

---

## 4. Findings

### BLOCKING

*None.*

### MAJOR

*None.*

### MINOR

1. **MINOR-1 (`k4d12/PROOF_K4D12.md:166-198, 234`; `k4d12/CRITIQUE_K4D12.md:58-59`) — §3A residual-table exhaustiveness is computer-verified, not hand-proved.**
   - **Evidence:** `PROOF_K4D12.md:234` states *"All lemmas now have hand proofs (§2–§4A); the computer checks only cross-check case coverage."* In §3A, `HC5`, `HC6+`, the `|M| ≤ 4` cases of (P6), and each individual path witness in `R1–R7, E, A1–A4` are proved by hand, but the claim that no other `|M| = 5` configurations survive Shortcut A (`PROOF_K4D12.md:166-168, 181-183`) or Shortcuts B & C (`PROOF_K4D12.md:185-198`) is established only via `checks/lemma7a_hand.py` iterating over all 27,896 labeled graphs. (This has zero impact on Lean soundness, since `L7P6`/`L7AH` prove Lemma 7A unconditionally inside the Lean kernel without using §3A.)
   - **Exact fix:** Edit `PROOF_K4D12.md:234` (and `CRITIQUE_K4D12.md:58-59`) to state accurately that §3A reduces Lemma 7A via hand-proved shortcuts to 7+1 / 4 residual classes whose exhaustiveness is checked by `checks/lemma7a_hand.py` (while Lean verifies Lemma 7A unconditionally in the kernel via adjacency-bit case trees), or add the manual `|M| = 5` classification proving no other cases escape Shortcuts A/B/C.

2. **MINOR-2 (`k4d12/PROOF_K4D12.md:4-5, 21`) — Stale pre-completion text in `PROOF_K4D12.md`.**
   - **Evidence:** `PROOF_K4D12.md:4-5` still reads *"The finite lemmas marked **[computer-checked]** were verified by exhaustive enumeration (`checks/*.py`). They do **not** yet have hand proofs; see §6"*, and `PROOF_K4D12.md:21` retains `[computer-checked]` on Lemma 7A, contradicting lines `74`, `103`, and `234-235` updated after §3A/§4A and the Lean formalization were completed.
   - **Exact fix:** Update `PROOF_K4D12.md:4-5` and `line 21` to match §6 (and regenerate `PROOF_K4D12.md.sha256`).

3. **MINOR-3 (`k4d12/PROOF_K4D12.md:8-9, 23, 26`) — Minor cell-map precision notes.**
   - **Evidence:** `PROOF_K4D12.md:8-9` singles out cell `(2, 5)` as tight at `63`; under `h_D12(4) = 27`, cell `(3, 4)` is equally tight in the table (`12·3 + 27 = 63`, `PROOF_K4D12.md:23`, though `ex(9, C_8) = 24` would leave slack 3). Also, in the Wall-2 row (`PROOF_K4D12.md:26`), cells `(5, 0)` and `(5, 1)` satisfy the naive bound `12|U| + h_12(T) ≤ 63` (`60` and `63`), so only `(5, 2), (6, 0), (6, 1), (7, 0)` strictly exceed `63` naively (routing all 6 cells with `|U| ≥ 5, T ≤ 2` uniformly through Wall 2 is completely valid).
   - **Exact fix:** Add a one-line parenthetical in `PROOF_K4D12.md:8-9` noting `(3, 4)` is also tight under `h_12(4) = 27` (with slack 3 under true `ex(9, C_8) = 24`) and in `line 26` noting `(5, 0), (5, 1)` already satisfy the naive bound `≤ 63`.

4. **MINOR-4 (`k4d12/BUILD_PROGRESS.md:1, 114, 118`; `k4d12/PLAN_K4D12.md:51`; `k4d12/CRITIQUE_K4D12.md:64`) — Build-log header typo, `0.2 MiB` peak discrepancy, and uncommitted `REPLAY_PROGRESS.md`.**
   - **Evidence:** `BUILD_PROGRESS.md:1` reads `# K4D13 Lean Build Progress` instead of `K4D12`. `PLAN_K4D12.md:51` and `CRITIQUE_K4D12.md:64` report `Peak 913.6 MiB`, whereas `BUILD_PROGRESS.md:114` records `PassMax = 913.8 MiB` (`VmHWM = 911.2 MiB`, `ru_maxrss = 913.8 MiB`) on `K4D12.Wall2_Case2_D12`; the `913.6 MiB` figure is not backed by any committed progress log because `$OUT/REPLAY_PROGRESS.md` was not saved into `k4d12/`. Also `BUILD_PROGRESS.md:118` ends with a lone rebuild of `K4D12.Cell43` (`18:56:31`) after `Main`/`Sanity_D12` (`18:56:20–21`), relying on the separate cold replay (`OLEAN_HASHES_replay.sha256`, `18:58:00`) to evidence downstream parity.
   - **Exact fix:** Fix `BUILD_PROGRESS.md:1` to `# K4D12 Lean Build Progress`, update `PLAN_K4D12.md:51` and `CRITIQUE_K4D12.md:64` to cite `913.8 MiB` (matching `BUILD_PROGRESS.md:114`), or commit `REPLAY_PROGRESS.md` alongside `OLEAN_HASHES_replay.sha256` and report both peaks.

5. **MINOR-5 (`k4d12/replay.sh:20-26`; `k4d12/tools/verify_upstream.py:6`; `k4d12/tools/compile_k4d12.py:235`; `k4d12/OLEAN_HASHES_build.sha256`) — Replay manifest ordering, missing self-check, and hardcoded `/tmp/K4D13` paths.**
   - **Evidence:** `replay.sh:26` sorts `$OUT/OLEAN_HASHES_replay.sha256` alphabetically, while `OLEAN_HASHES_build.sha256` is in `replay_modules.txt` order (causing an unsorted `diff` to fail even though all 35 digests match bit-for-bit). `replay.sh` does not diff `$OUT/OLEAN_HASHES_replay.sha256` against `$R/k4d12/OLEAN_HASHES_replay.sha256` at the end. In addition, `replay.sh:20-21`, `verify_upstream.py:6`, and `compile_k4d12.py:235` hardcode ephemeral `/tmp/K4D13/*` and `/tmp/mlp.txt` paths with no env override (fail-closed if `/tmp` is cleared, but not self-contained across reboots without first re-running PR #237's replay).
   - **Exact fix:** Sort `OLEAN_HASHES_build.sha256` canonically to match `OLEAN_HASHES_replay.sha256`, append `diff -u "$R/k4d12/OLEAN_HASHES_replay.sha256" "$OUT/OLEAN_HASHES_replay.sha256"` to `replay.sh:26-27`, and parameterize `UPSTREAM_K4D13=${UPSTREAM_K4D13:-/tmp/K4D13}` in `replay.sh` and `verify_upstream.py`.

6. **MINOR-6 (`k4d12/tools/__pycache__/gen_star5.cpython-313.pyc`; `k4d12/tools/compile_k4d12.py:138-176`; `k4d12/src/K4D12/Wall1_D12.lean:120, 169`) — Minor build-tooling & copy-over hygiene.**
   - **Evidence:** A stale Python bytecode artifact `k4d12/tools/__pycache__/gen_star5.cpython-313.pyc` is present in `k4d12/tools/`. `compile_k4d12.py:138-176` (`--verify-upstream-parity`) is an unadapted copy from `k4d13` checking only 59 (`21 KGen + 38 KGLow`) of the 72 upstream oleans (omitting the 13 `K4D13` oleans, which `verify_upstream.py` checks instead). Local identifiers `hsum_hd13` and `h19` (for `16 ≤ ...`) in `Wall1_D12.lean:120, 169` are harmless copy-over names from `K4D13.Wall1_D13`.
   - **Exact fix:** Remove `k4d12/tools/__pycache__/`, and update `compile_k4d12.py`'s `verify_upstream_parity()` to invoke or match `verify_upstream.py` (all 72 modules).

---

## 5. Independent Verification Scripts (`/tmp/nrev244`)

All independent checks were written from scratch in `/tmp/nrev244` and executed under `ulimit -v 1500000`, `timeout 600`, `nice -n 19`:

- `/tmp/nrev244/verify_all.py`: recomputed `hCPW(4, t)`, superadditivity of `h_D12`, all 36 `(|U|, T)` cells at `Δ = 12`, first-principles `baseZ` and Wall-2 `Case 1`/`2a`/`2b` arithmetic, exhaustive `n = 8` (`24,158` graphs with `≥ 24` edges + `23`-edge check), exhaustive `Star5` (`1,024` graphs on `Fin 5`), and exhaustive `Lemma 7A` (`27,896` graphs on `Fin 7` via independent bitmask DP) — **all PASS**.
- `/tmp/nrev244/verify_hygiene_and_regen.py`: verified 35-module parity, topological import order, bit-for-bit `OLEAN_HASHES_build` == `OLEAN_HASHES_replay`, exact code leaf counts (`875`, `983`, `174`, `111`), exhaustive classification of all `2,172` non-comment `decide` lines (`3,783` invocations; 0 over graphs), byte-for-byte regeneration of all 21 generated Lean artifacts, `BUILD_PROGRESS.md` peak memory (`913.8 MiB` `PassMax`), and all `PROOF_K4D12.md` §3A/§4A witnesses — **all PASS**.

---

## 6. Verdict

**ACCEPT**

The headline theorem `K4D12.c8free_strongClique_le_d12` (together with `_maxDegree_d12`, `_fin_d12`, and the sharpness/anti-vacuity witnesses in `Sanity_D12`) is statement-faithful in pure Mathlib, mathematically complete and sound across all 36 `(|U|, T)` cells with zero hidden `Δ ≥ 13` assumptions, free of `sorry`/`admit`/`native_decide`/extra axioms/`decide`-over-graphs, verified under the `1000 MiB` per-module memory cap (`913.8 MiB` peak), bit-for-bit reproducible on cold replay across all 35 `.olean` modules, and validated by the 16-test tamper/sorry-propagation suite. The 6 `MINOR` items above are strictly documentation and tooling polish and do not affect acceptance.
