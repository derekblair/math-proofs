# Independent Adversarial Peer Review of PR #237: `STRC6/k4d13` ($C_8$-Free Strong Clique Bound $\omega'_2(G) \le 7(\Delta - 3)$ for $\Delta \ge 13$)

- **Reviewer:** Fresh independent peer-review session (`BRIEF_NREV237.md`)
- **Date:** 2026-12-03 (PST)
- **Scope Audited (Read-Only):**
  - Documentation & manifests: `k4d13/PROOF_K4D13.md` (`sha256` OK), `k4d13/PLAN_K4D13.md` (`sha256` OK), `k4d13/PLAN_K4D13_ERRATA.md` (`sha256` OK), `k4d13/CRITIQUE_K4D13.md` (`sha256` OK), `k4d13/PORT_DIFF_LOG.md`, `k4d13/BUILD_PROGRESS.md`, `k4d13/OLEAN_HASHES_build.sha256`, `k4d13/OLEAN_HASHES_replay.sha256`.
  - All `13` Lean source modules in `k4d13/src/K4D13/` (`2,522` LOC total), plus the `21` reused `KGen` modules (`kgen/src/KGen/`, `kgen/HASHES.sha256` `33/33` OK) and `38` reused `KGLow` modules (`kglow/src/KGLow/`, `kglow/HASHES.sha256` `40/40` OK).
  - Replay, build tooling, and audit artifacts: `k4d13/replay.sh`, `k4d13/replay_modules.txt`, `k4d13/tools/{compile_k4d13.py,lean_build.py,gen_setup.py,check_port_diff.py}`, `k4d13/audit/{AuditAxioms.lean,AuditTypes.lean,axioms.out,types.out,tamper.py}`.
  - Independent Python checks executed strictly under `/tmp/nrev237/` (`ulimit -v 1500000`, `nice -n 19`, `timeout 600`; zero `lean`/`lake`/`git` invocations): `check_math.py`, `check_hygiene_and_build.py`, `check_details.py`, `check_mem_all.py`.

---

## Executive Summary

- **Headline Result & Mathematics:** **SOUND.** Every `C_8`-free finite simple graph `G` with `G.maxDegree ≤ Δ`, `13 ≤ Δ`, has every strong clique `C` of size `≤ 7 * (Δ - 3)` (`K4D13.c8free_strongClique_le_d13`, plus `_maxDegree_d13`, `_fin_d13`, exact sharpness `hairyKDelta_attains_d13` / `boundary_k4_d13`, `Fin 0` non-vacuity, `Δ ≥ 14` stability, `Δ = 13` equality stability, and `Δ ≥ 13` exact extremal uniqueness `c8free_strongClique_unique_d13`). All `36` $(|U|, T)$ cells, all `15` integer inequalities and `6` quadratic identities, both conceptual `HamAvg` small-graph theorems (`ex(7, P_7) = 15 → ex(9, C_8) ≤ 29` and Hamilton-connectedness of all `232` labeled 7-vertex graphs with `|E| ≥ 19`), and all upstream `KGen`/`KGLow` dependencies were independently verified with **zero** mathematical gaps and **zero** hidden `Δ ≥ 14` leaks.
- **Lean Statement Fidelity & Hygiene:** **CLEAN.** Pure Mathlib headline statements, universe-polymorphic `{V : Type u_1}`, zero `[DecidableEq V]` on bound/uniqueness, zero `open scoped Classical` in public headers, zero `sorry`/`admit`/`axiom`/`native_decide`/`ofReduceBool`/`trustCompiler`/`Mathlib.Tactic.*` across all `72` modules (`13` `K4D13` + `59` upstream), zero `decide` over graphs, standard axioms `[propext, Classical.choice, Quot.sound]` on all `12` audited theorems in `audit/axioms.out`, and dual-measured per-module peak RSS `≤ 954.5 MiB ≤ 1,000 MiB` on every single build attempt in `BUILD_PROGRESS.md`.
- **Issues Found:** **`0 BLOCKING`**, **`1 MAJOR`**, **`4 MINOR`**.
  - **`MAJOR-1`**: Unexplained `.olean` SHA-256 mismatch on `K4D13/Arith_D13.olean` between `k4d13/OLEAN_HASHES_build.sha256:1` (`863ebdeaed21...`) and `k4d13/OLEAN_HASHES_replay.sha256:1` (`c967bd71e45c...`) — accompanied by an undocumented post-build `Native` recompile at `k4d13/BUILD_PROGRESS.md:98` (`17:02:38`) — contradicting Gate V1's `live == cold` bit-for-bit parity requirement (`PLAN_K4D13.md:340`). All other `71/72` `.olean`s (including every downstream consumer of `Arith_D13`) match bit-for-bit.
  - **`MINOR-1`–`MINOR-4`**: Incomplete self-verification in `replay.sh` and omitted cold-replay/tamper outputs (`REPLAY_PROGRESS.md`, `tamper_results.json`); minor `AuditTypes`/`AuditAxioms`/`tamper.py` coverage & match-uniqueness gaps; minor documentation drift (`PORT_DIFF_LOG.md:19` LOC `188` vs `186`, `11` vs `13` modules, `Δ = 14` gap `0` phrasing); `P7Free_N7` at `954.5 MiB` (passes `≤ 1,000 MiB` cap, slightly above `950 MiB` Gate-0A advisory) and `smaps_file_kb` clean-only accounting.
- **Verdict:** **`ACCEPT-AFTER-FIXES`** (pending resolution of `MAJOR-1` so `72/72` `.olean` parity is cleanly established).

---

## 1. Statement Fidelity Audit

All headline and bonus theorems were inspected directly in `k4d13/src/K4D13/{Main,Sanity_HairyK,StabilityUnique_D13}.lean`, verified against `k4d13/audit/AuditTypes.lean` and `k4d13/audit/types.out`, and traced through every reused definition in `kgen/src/KGen/` and `kglow/src/KGLow/`.

| Declaration | Location (`file:line`) | Audit Result |
|---|---|---|
| `K4D13.c8free_strongClique_le_d13` | `k4d13/src/K4D13/Main.lean:22-32`; `k4d13/audit/types.out:3-12`; `k4d13/audit/AuditTypes.lean:9-18` | **EXACT.** Universe-polymorphic `{V : Type u_1} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}`, hypotheses `13 ≤ Δ`, `G.maxDegree ≤ Δ`, `¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8`, `(C : Finset (Sym2 V))`, `∀ e ∈ C, e ∈ G.edgeSet`, pairwise `G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2`, concluding `C.card ≤ 7 * (Δ - 3)`. Zero `[DecidableEq V]`, zero `Classical` in signature, zero `ℕ`-underflow (`Δ - 3 ≥ 10`). |
| `K4D13.c8free_strongClique_le_maxDegree_d13` | `k4d13/src/K4D13/Main.lean:52-62`; `k4d13/audit/types.out:13-21` | **EXACT.** Specializes `Δ = G.maxDegree` with `13 ≤ G.maxDegree` (`le_rfl`). |
| `K4D13.c8free_strongClique_le_fin_d13` | `k4d13/src/K4D13/Main.lean:65-76`; `k4d13/audit/types.out:22-30` | **EXACT.** Specializes `V = Fin N`. |
| `K4D13.hairyKDelta_attains_d13`, `boundary_k4_d13`, `empty_graph_nonvacuity_d13` | `k4d13/src/K4D13/Sanity_HairyK.lean:20-51`; `k4d13/audit/types.out:31-33` | **ANTI-VACUOUS & SHARP.** Directly instantiates `c8free_strongClique_le_maxDegree_d13` on `KGLow.hairyKDelta 4 Δ` for all `13 ≤ Δ` (`70` edges on `56` vertices, `maxDegree = 13` at `Δ = 13`), and instantiates `c8free_strongClique_le_fin_d13` on `(⊥ : SimpleGraph (Fin 0))` with `C = ∅`. |
| `K4D13.c8free_strongClique_stability_d14`, `_d13_eq` | `k4d13/src/K4D13/StabilityUnique_D13.lean:107-144` | **EXACT.** Explicit `[DecidableEq V]` (only needed for `Finset.filter` in conclusion); `6 * Δ - 7` has zero `ℕ` underflow for `14 ≤ Δ` (`84 - 7 = 77`). (See `MINOR-3` for `Δ = 14` gap-`0` wording.) |
| `K4D13.c8free_strongClique_unique_d13` | `k4d13/src/K4D13/StabilityUnique_D13.lean:165-177`; `k4d13/audit/types.out:34-45` | **EXACT.** Pure Mathlib `Nonempty (((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce {v : V | ∃ w, s(v, w) ∈ C}) ≃g KGLow.hairyKDelta 4 Δ)` for all `13 ≤ Δ`, universe-polymorphic `Type u_1`, zero `[DecidableEq V]`. |

**Faithfulness of Reused Definitions (Verified Directly in Upstream Source):**
- `KGen.IsC2kFree` (`kgen/src/KGen/Defs.lean:25-26`): `¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k` — definitionally identical to `hC8` at `k = 4`.
- `KGen.CCKP43M.IsStrongCliqueSet` & `strongAdj_iff_lineGraph_edist_le_two` (`kgen/src/KGen/CCKP43M/Defs_A.lean:30-36, 83-117`): proves exact iff between `∃ a b, a ∈ e₁ ∧ b ∈ e₂ ∧ (a = b ∨ G.Adj a b)` and Mathlib's `G.lineGraph.edist e₁ e₂ ≤ 2` (checked for walk lengths `0, 1, 2`).
- `KGLow.hairyKDelta` & `hairyKDelta_sharp` (`kglow/src/KGLow/Sanity_HairyK.lean:22-53, 183-292`): `H_{4, Δ}` on `Fin (7 * (Δ - 5))` (`56` vertices at `Δ = 13`) is independently verified in `/tmp/nrev237/check_math.py` to have `K_7` core + `Δ - 6` pendant leaves per core vertex, `maxDegree = Δ`, `7 * (Δ - 3)` edges, `C_8`-free, and strong clique = all edges.

---

## 2. Independent Mathematical Audit

All cells, integer inequalities, polynomial identities, and small-graph theorems were independently recomputed from scratch in `/tmp/nrev237/check_math.py` (without trusting tables in `PROOF_K4D13.md` or `CRITIQUE_K4D13.md`).

### 2.1 Exhaustive Recomputation of All `36` $(|U|, T)$ Cells ($|U| + T \le 7$) at $\Delta = 13$ (and $\Delta \ge 14$)

There are $\sum_{u=0}^7 (8 - u) = 36$ integer pairs $(|U|, T)$ with $|U| + T \le 7$. Every cell is covered by a mutually exclusive branch in `K4D13/Main.lean:40-49` and `K4D13/StabilityUnique_D13.lean:43-54`:

| Branch | Exact Cells (`file:line`) | Count | Bound at $\Delta = 13$ (vs `70`) | $\Delta = 13$ Eq. / $\Delta \ge 14$ Stab. (`|C| ≥ 6Δ - 7`) | Verified |
|---|---|---:|---|---|---|
| **Wall 1A** ($T \in \{4..7\}$) | `(0..3,4),(0..2,5),(0..1,6),(0,7)` (`Wall1_D13.lean:259-287`) | `10` | `h_D13 = [0,3,10,21,29,39,42,56]`: $T=4$: `68` (`-2`); $T=5$: `65` (`-5`); $T=6$: `55` (`-15`); $T=7$: `56` (`-14`) | Strict refutation with slack $\ge 2 + T(\Delta - 13) \ge 2 + 4(\Delta - 13)$ | **PASS** |
| **Wall 1B** ($T = 3, |U| \le 3$) | `(0,3),(1,3),(2,3),(3,3)` (`Wall1_D13.lean:306-311`) | `4` | $\le 3 \cdot 13 + 21 = 60$ (`-10`) | Strict refutation (`-10` at $\Delta = 13$; $\le (6\Delta - 7) - 14$ at $\Delta \ge 14$) | **PASS** |
| **Wall 1B** ($T = 3, |U| = 4$) | `(4,3)` (`Wall1_D13.lean:312-329`, `T3_K47.lean:97-183`, `Dense7_Core.lean:142-220`) | `1` | Split on $|E(H - U)| \le 18$ (`≤ 70`, eq. killed by $K_{4,7} \supseteq K_{4,4}$) vs $\ge 19$ (unique 7-vert comp $U'$: $G[U'] = K_7 \implies \le 70$, else $\le 6\Delta - 12 = 66$) | Only 5-property $K_7$ core $U'$ survives for both $\Delta = 13$ eq. and $\Delta \ge 14$ stab. ($4\Delta + 18 \le 6\Delta - 10$; $6\Delta - 12 = (6\Delta - 7) - 5$) | **PASS** |
| **Strict-Deficit** ($T \le 2, |U| \le 4$) | `{0..4} × {0..2}` (`Arith_D13.lean:28-34`, `Wall2_D13.lean:17-27,106-107`) | `15` | $\le 4 \cdot 13 + 10 = 62$ (`-8`) | Strict refutation: $4\Delta + 10 + (\Delta - 13) + 8 \le 7(\Delta - 3)$ for all $\Delta \ge 13$ | **PASS** |
| **Wall 2** ($T \le 2, |U| \in \{5,6,7\}$) | `(5,0..2),(6,0..1),(7,0)` (`Arith_D13.lean:37-124`, `Wall2_Case2_D13.lean`, `Wall2_D13.lean:29-201`) | `6` | Coarse $T \le d \in \{0,1,2\}$ Staircase: min margins `+4` ($b=0, d=2$), `L ≥ 26 > 2` (Case 2a), `+5` (Case 2b, $d=0, b=1, j=0$) | At $\Delta = 13, \delta = 1$: min margins `+2` ($b=0, d=2$), `L ≥ 24 > 2` (Case 2a), `+3` (Case 2b, $d=0, b=1, j=0$). Only $(d=0, T=0, b=0, G[U]=K_7)$ survives | **PASS** |
| **Total** | **All $|U| + T \le 7$** | **`36`** | **Every cell $\le 70$** | **Only a 5-property $K_7$ core survives** | **36/36** |

Confirmed $\Delta = 12$ tightness: at $\Delta = 12$ (target $63$), Wall 1A fails at $T = 4, |U| = 3$ ($3 \cdot 12 + 29 = 65 > 63$), Wall 1B fails at $(4, 3), |E| = 18$ ($4 \cdot 12 + 18 = 66 > 63$), and Wall 2 fails at $(b = 0, d = 2)$ (`margin = 0`) and Case 2b $(d = 0, b = 2, j = 1)$ (`margin = 0`).

### 2.2 Integer Inequalities, `ℕ`-Subtraction Safety, and Small-Graph Proofs

- **`h_D13` Superadditivity (`Wall1_D13.lean:21-37`):** Independently checked all `36` pairs with `a + b ≤ 7` (`PASS`; tight positive pairs `(1,5), (3,3), (5,1)`). Verified `hCPW(4, 0..7) = [0, 3, 10, 21, 32, 39, 42, 56]` directly from `kglow/src/KGLow/CliquePaddedWoodall_Core.lean:24-28`. Confirmed `a + b = 8` fails on `5` pairs (`(1,7), (3,5), (4,4), (5,3), (7,1)`), validating Tamper K.
- **Wall 2 Arithmetic (`Arith_D13.lean:28-124`, `Wall2_Case2_D13.lean:34-46`):** Independently verified all `6` Case 2b polynomial identities (`Arith_D13.lean:100-124`) and checked all integer tuples across `Δ ∈ [13, 34]`, all 3 modes (`A1`, `Eq13`, `Stab14`), `d ∈ {0,1,2}`, `0 ≤ b ≤ 7 - d`, `0 ≤ j ≤ 7 - d - b` with `0` failures. Verified `case2_mstar_le_d13` (`Wall2_Case2_D13.lean:34-41`) has zero `ℕ`-to-`ℤ` subtraction discrepancy for all `Δ ≥ 13, j ≥ 0`.
- **`Staircase_Realize_Low` (`Staircase_Realize_Low.lean:42-183`):** Binding Errata `E1` (`PLAN_K4D13_ERRATA.md:3-5`) is faithfully implemented: `(hΔ : 2 * k ≤ Δ)` (`8 ≤ Δ` at `k = 4`) eliminates the `Δ - 2 * k + 2` `ℕ`-underflow that occurs at `Δ = 2 * k - 1` (`checked for k ∈ [3, 11]`), and the entire helper + proof body matches frozen `KGLow/Staircase_Realize.lean` byte-for-byte (`142/142` non-blank lines).
- **Small-Graph Fact I (`P7Free_N7.lean:42-145`, `N9_P7Free.lean:20-166`):** Independently checked all `1,044` non-isomorphic 7-vertex graphs via NetworkX atlas: exact `ex(7, P_7) = 15` (unique extremal `K_6 ⊔ K_1`). `P7Free_N7` proves `≤ 15` conceptually via `KGen.weighted_cycle_ham_avg` (`n = 7`: `2 * 16 = 32 > 30 = 6 * 5`), and `N9_P7Free` proves `ex(9, C_8) ≤ 29` (`d ≤ 6 → 27`; `d = 7, r ≤ 1 → 7 + 15 + 7 + 0 = 29`; `d = 8, r = 0 → 8 + 20 = 28` via `KGLow.two_mul_card_edges_le_of_no_path`).
- **Small-Graph Fact II (`HamConn7.lean:101-337`, `Dense7_Core.lean:48-220`, `T3_K47.lean:97-183`):** Independently checked all `232` labeled 7-vertex graphs with `|E| ≥ 19` across all `42` ordered vertex pairs (`9,744 / 9,744` pairs): exact identity `∑_{a ≠ b} w(a, b) = ∑_{r ∈ R} deg(r) ≥ 26 > 25` holds everywhere, giving `≥ 24` guaranteed (actual min `36`) Hamiltonian `(u, v)`-paths. Verified Corollary 4.3 (`dense7_ext_deg_le_one`), Theorem 4.4 (`dense7_hits_all_edges` via `C(5,2) = 10 > 2`, and `dense7_structure_or_bound`: `K_7` core OR `6Δ - 12`), and Lemma 5.3 (`t3_u4_e18_eq70_absurd`: `13 - 3 * 2 = 7 ≥ 4` gives `K_{4,4} ⊇ C_8`).

### 2.3 Audit for Hidden `Δ ≥ 14` / `4 * k - 2 ≤ Δ` / `threshR1` Hypotheses in Reused Upstream Lemmas

Every upstream `KGen` / `KGLow` declaration invoked by `K4D13` was checked directly in source for `Δ` preconditions:

| Reused Upstream Lemma | Source (`file:line`) | Exact `Δ`/`k` Hypothesis | Safe at `k = 4, Δ = 13`? |
|---|---|---|---|
| `KGen.tutte_berge_exists_strongClique` | `kgen/src/KGen/UnifiedAccounting.lean:292` | `3 ≤ k` | **YES** (no `Δ`) |
| `KGen.weighted_cycle_ham_avg`, `sum_erase_adj` | `kgen/src/KGen/HamAvg.lean:143,202` | `2 ≤ n, 0 < n`, arbitrary non-symm `w` | **YES** (no `Δ`) |
| `KGen.complete_bipartite_isCycle_two_mul` | `kgen/src/KGen/Step5Bipartite.lean:109` | `3 ≤ k` | **YES** (no `Δ`) |
| `KGLow.woodall_thm4_c2kfree` | `kglow/src/KGLow/Woodall_Thm4.lean:333` | `3 ≤ k`, `4 * k - 3 ≤ n` (`13 ≤ n`) | **YES** (no `Δ`) |
| `KGLow.card_edges_le_hCPW_component` | `kglow/src/KGLow/CliquePaddedWoodall.lean:203` | `3 ≤ k`, `t ≤ 2 * k - 1` | **YES** (no `Δ`) |
| `KGLow.two_mul_card_edges_le_of_no_path` | `kglow/src/KGLow/K4_PathFree.lean:126` | `2 ≤ ℓ` | **YES** (no `Δ`) |
| `KGLow.common_neighbors_ge_of_nonadj_sharp` | `kglow/src/KGLow/Step5Bipartite_Sharp.lean:233` | `3 ≤ k` | **YES** (no `Δ`) |
| `KGLow.no3T_master_ineq`, `no3T_subset_compl_bound` | `kglow/src/KGLow/No3T_Accounting.lean:188,274` | `3 ≤ k`, `k ≤ Δ`, `d ≤ k - 1` (`4 ≤ 13`, `d ≤ 2 ≤ 3`) | **YES** |
| `KGLow.stability_shift_ge` | `kglow/src/KGLow/Staircase_Arith.lean:126` | none on `Δ₀` | **YES** |
| `KGLow.exists_simpleCycle_2k_of_strict_avg` | `kglow/src/KGLow/Staircase_Ham.lean:21` | `3 ≤ k`, `3 ≤ m ≤ 2 * k - 1` | **YES** (no `Δ`) |
| `KGLow.c2k_of_simpleCycle_2k_list` | `kglow/src/KGLow/Staircase_Expand.lean:242` | `3 ≤ k`, `1 ≤ n` | **YES** (no `Δ`) |
| `KGLow.prefix_partition` | `kglow/src/KGLow/Staircase_Case2Lower.lean:48` | none | **YES** |
| `KGLow.hairyKDelta_sharp`, `iso_hairyKDelta_of_structure` | `kglow/src/KGLow/Sanity_HairyK.lean:183`; `StabilityUnique_Iso.lean:30` | `3 ≤ k`, `2 * k - 1 ≤ Δ` (`7 ≤ 13`) | **YES** |

**Result:** **Zero** hidden `Δ ≥ 14`, `4 * k - 2 ≤ Δ`, or `threshR1` dependencies anywhere in `K4D13`.

---

## 3. Lean Hygiene, Memory Methodology, and Replay Audit

All `72` modules listed in `k4d13/replay_modules.txt` (`21` `KGen` + `38` `KGLow` + `13` `K4D13`) were scanned comment-stripped via `/tmp/nrev237/check_hygiene_and_build.py`, `/tmp/nrev237/check_details.py`, and `/tmp/nrev237/check_mem_all.py`:

1. **Forbidden Constructs & Axioms (`0` Violations):**
   - Comment-stripped scan across ALL `13` `K4D13` files AND ALL `59` reused upstream `KGen`/`KGLow` files found **`0` matches** for `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `partial`, `implemented_by`, `extern`, `csimp`, `opaque`, `debug`, `set_option`, `local instance`, `import Mathlib.Tactic`, bare `import Mathlib`, or `#eval`.
   - `k4d13/audit/axioms.out:3-14` reports **strictly `[propext, Classical.choice, Quot.sound]`** for all `12` audited theorems (`c8free_strongClique_le_d13`, `_maxDegree_d13`, `_fin_d13`, `hairyKDelta_attains_d13`, `boundary_k4_d13`, `empty_graph_nonvacuity_d13`, `c8free_strongClique_stability_d14`, `c8free_strongClique_stability_d13_eq`, `c8free_strongClique_unique_d13`, `hamConn_seven_of_edges_ge_19`, `c8free_n_le_9_edges_le_29`, `p7free_n7_edges_le_15`).
   - Direct inspection of `K4D13/Main.lean` + `Wall1_D13.lean` + `Wall2_D13.lean` + `Wall2_Case2_D13.lean` + `StabilityUnique_D13.lean` confirms all `13` `K4D13` modules are genuinely called in the proof terms (`closure(Main) = 59` modules including `11` `K4D13` modules; `closure(Main, Sanity_HairyK, StabilityUnique_D13) = 72` modules = exact `replay_modules.txt`, `0` unused, `0` topological violations).
2. **`decide` Hygiene (`0` Graph/Large-Type `decide`):**
   - Every `decide` in `K4D13` (`96` total occurrences across `13` files) was inspected: `95` are trivial constant numeric facts (`0 < 6`, `2 ≤ 6`, `0 < 7`, `2 ≤ 7`, `3 ≤ 4`, `0 * -1 ≤ 2`, `Nat.choose 6 2 = 15`, etc.), and `1` (`k4d13/src/K4D13/Wall1_D13.lean:35-36`) checks `h_D13` superadditivity on `Fin 8 × Fin 8` (`64` concrete `ℕ` pairs). Zero `decide` over graphs or permutations (`HamConn7` and `P7Free_N7` use the algebraic identity `KGen.weighted_cycle_ham_avg` rather than enumerating `S_6`/`S_7`).
   - All `72` `decide` occurrences in the `59` reused upstream modules are likewise only small numeric/boolean checks (`0 < n`, `2 ≤ n`, `3 ≤ k`, etc.).
3. **LOC Cap, Classical Scoping, and Workspace Cleanliness:**
   - All `13` `K4D13` `.lean` files are `54–340` LOC (strictly `≤ 395` cap; total `2,522` LOC).
   - Zero `open scoped Classical` in public headers; `open scoped Classical` appears ONLY inside `section ClassicalBridge` in `k4d13/src/K4D13/Wall1_D13.lean:64` (and local `classical` / `Classical.decEq` inside proof bodies only).
   - Zero leftover `.olean`, `.ir`, `.ir.sig`, `.setup.json`, `.olean.private`, or `.olean.server` artifacts inside `k4d13/`.
   - Frozen upstream integrity verified: `kgen/HASHES.sha256` `33/33` OK, `kglow/HASHES.sha256` `40/40` OK; `21/21` `KGen` `.olean`s match 4-way (`k4d13_build == k4d13_replay == kglow == kgen`), and `38/38` `KGLow` `.olean`s match 3-way (`k4d13_build == k4d13_replay == kglow`).
4. **Per-Module Memory Claims (`≤ 1,000 MiB`) & Measurement Methodology:**
   - Audited `k4d13/tools/lean_build.py:66-237, 257-325` and `k4d13/tools/compile_k4d13.py:175-282, 341-343`: each module runs sequentially in an isolated `os.fork()` child via `run_low_lean_candidate_v3.sh 600` (`lean -j1 -M 1400 -s 65536 -DElab.async=false --setup=...`, omitting `.olean.private`/`.olean.server`). Peak RSS is dual-measured via (a) `50 ms` polling of `/proc/<lean pid>/status` (`VmHWM`) and `/proc/<lean pid>/smaps_rollup` (`Rss`, `Anonymous`, `Clean`), AND (b) kernel-exact `resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss` after `proc.wait()`, enforcing `PassMax = max(VmHWM, ru_maxrss) ≤ 1000.0 MiB` (`sys.exit(2)` on breach).
   - All `94` rows in `k4d13/BUILD_PROGRESS.md` (`73` `rc=0` rows covering all `72` modules) have non-zero measured `VmHWM`, `ru_maxrss`, and `smaps Rss`, zero rows where `PassMax ≠ max(VmHWM, ru_maxrss)`, and **`0` rows exceeding `1,000 MiB`**:
     - Peak across all attempts (incl. `rc=1`): `968.3 MiB` (`K4D13.N9_P7Free` pre-split, `BUILD_PROGRESS.md:70`).
     - Peak across all `72` `rc=0` modules: **`954.5 MiB`** (`K4D13.P7Free_N7`, `BUILD_PROGRESS.md:74`, `VmHWM=954.5`, `ru_maxrss=954.5`, `smaps Rss=953.3`), followed by `KGLow.Woodall_VineMin` (`915.3 MiB`, L36), `KGLow.Woodall_VineAlt` (`909.3 MiB`, L37), and `K4D13.Wall2_Case2_D13` (`901.1 MiB`, L82).
     - All `13` `K4D13` source `.lean` file mtimes strictly precede their final `rc=0` timestamps in `BUILD_PROGRESS.md`.
5. **`replay.sh` & Build-vs-Replay Parity Audit:**
   - `k4d13/replay.sh:1-27` genuinely compiles all `72` modules (`21 KGen + 38 KGLow + 13 K4D13`) from unmodified `.lean` sources into a fresh empty `$OUT` directory (using `--extra-olean-dir "$OUT/olean"` only, gating every Lean start on `memacct.py effective_free >= 0`, and enforcing `≤ 1000 MiB` via `compile_k4d13.py`).
   - **HOWEVER**, `k4d13/OLEAN_HASHES_build.sha256` and `k4d13/OLEAN_HASHES_replay.sha256` differ on `K4D13/Arith_D13.olean` (`MAJOR-1`), and `replay.sh` omits automated parity/warning/audit checks (`MINOR-1`).

---

## 4. Findings Registry (`0 BLOCKING`, `1 MAJOR`, `4 MINOR`)

### `MAJOR-1`: Unexplained `.olean` SHA-256 Mismatch on `K4D13/Arith_D13.olean` Between Build and Replay Manifests

- **Evidence:**
  - `k4d13/OLEAN_HASHES_build.sha256:1` (mtime `2026-11-30 16:54:47`):
    `863ebdeaed2159b663f59710433cb85bf84ba845133a8998f7f4de3edc4885b7  ./K4D13/Arith_D13.olean`
  - `k4d13/OLEAN_HASHES_replay.sha256:1` (mtime `2026-11-30 17:03:07`):
    `c967bd71e45c8aafd5d31830dac8972721cbea7b605d4167e2a93af07828d50c  ./K4D13/Arith_D13.olean`
  - `k4d13/BUILD_PROGRESS.md:78` (`16:48:06`, `rc=0`, `wall=1.64s`, `pass=273.0 MiB`) vs. `k4d13/BUILD_PROGRESS.md:98` (`17:02:38`, `rc=0`, `wall=1.31s`, `pass=273.2 MiB`): `K4D13.Arith_D13` is the **only** module with two `rc=0` entries in `BUILD_PROGRESS.md`, with the second `Native` compile occurring 8 minutes *after* `OLEAN_HASHES_build.sha256` was written and 30 seconds *before* `OLEAN_HASHES_replay.sha256` was written, while `k4d13/src/K4D13/Arith_D13.lean` was last modified at `16:21:19`.
  - All other `71/72` `.olean` files (`21/21` `KGen`, `38/38` `KGLow`, `12/13` `K4D13`, including every downstream consumer `Wall2_Case2_D13`, `Wall2_D13`, `Main`, `Sanity_HairyK`, `StabilityUnique_D13`) match bit-for-bit across `OLEAN_HASHES_build.sha256` and `OLEAN_HASHES_replay.sha256`.
  - `k4d13/PLAN_K4D13.md:340` (Gate V1) explicitly requires `bit-for-bit .olean SHA-256 parity (live == cold)`, and no verification report in `k4d13/` documents or explains this discrepancy.
- **Impact Assessment (Why MAJOR, not BLOCKING):** Soundness and statement fidelity are unaffected (`Arith_D13.lean` is 127 LOC of pure `Init` integer arithmetic whose identities were independently verified; `audit/axioms.out` and `audit/types.out` at `17:03:07` were produced from the replay `.olean`s and verify `[propext, Classical.choice, Quot.sound]` across all 12 theorems; all downstream `.olean`s match bit-for-bit). Nonetheless, committing two disagreeing `.olean` hash manifests without diagnosis violates Gate V1 reproducibility documentation.
- **Exact Fix:** Run two fresh cold compiles of `K4D13.Arith_D13` into separate `/tmp` directories via `k4d13/tools/compile_k4d13.py` and compare their `.olean` SHA-256 hashes. If Lean `v4.33.1`'s `grind` produces non-deterministic `.olean` output on `K4D13/Arith_D13.lean`, replace the 8 simple quadratic `grind` calls (`k4d13/src/K4D13/Arith_D13.lean:42,49,102,106,110,115,119,123`) with deterministic `Int` algebra (`Int.mul_add`/`Int.add_mul`/`Int.sub_mul` + `omega`); otherwise regenerate `OLEAN_HASHES_build.sha256` from a clean build. Re-run `replay.sh` and confirm `72/72` exact parity (`diff -u OLEAN_HASHES_build.sha256 OLEAN_HASHES_replay.sha256` empty).

### `MINOR-1`: `replay.sh` Omits Automated Parity, Warning, Port-Diff, and Audit Checks; Replay/Tamper Telemetry Not Committed

- **Evidence:**
  - `k4d13/replay.sh:20-26`: compiles all `72` modules and dumps `$OUT/OLEAN_HASHES_replay.sha256`, but (a) line `24` prints only `head -1 "$OUT/log_$m.txt"` and never asserts zero compiler warnings on `K4D13.*` (`PLAN_K4D13.md:340`), (b) never diffs `$OUT/OLEAN_HASHES_replay.sha256` against `k4d13/OLEAN_HASHES_build.sha256` or runs `compile_k4d13.py:134` (`verify_upstream_parity`), (c) never invokes `audit/AuditAxioms.lean`, `audit/AuditTypes.lean`, or `tools/check_port_diff.py`, and (d) relies on pre-existing ephemeral `/tmp/mlp.txt` (`compile_k4d13.py:231`, `lean_build.py:14`).
  - `k4d13/` omits committed cold-replay memory telemetry (`REPLAY_PROGRESS.md`), `tamper.py` results (`tamper_results.json`), and a post-build `VERIFY_K4D13.md` / `README.md`.
- **Exact Fix:** Append (1) `diff -u "$R/k4d13/OLEAN_HASHES_build.sha256" "$OUT/OLEAN_HASHES_replay.sha256"`, (2) a check that `K4D13.*` logs contain no `warning:` lines, (3) `python3 -B "$R/k4d13/tools/check_port_diff.py"`, and (4) `AuditAxioms.lean` + `AuditTypes.lean` runs to `k4d13/replay.sh:25-27`; commit the resulting `REPLAY_PROGRESS.md` and `audit/tamper_results.json` (or summarize in `k4d13/VERIFY_K4D13.md`).

### `MINOR-2`: Minor Coverage & Match-Uniqueness Gaps in `audit/AuditTypes.lean`, `audit/AuditAxioms.lean`, and `audit/tamper.py`

- **Evidence:**
  - `k4d13/audit/AuditTypes.lean:9-24` restates only `c8free_strongClique_le_d13` (at `V : Type`) and `#check`s `5` declarations, omitting `c8free_strongClique_stability_d14`, `c8free_strongClique_stability_d13_eq`, `hairyKDelta_attains_d13`, `empty_graph_nonvacuity_d13`, and the planned `ULift.{1} (Fin 0)` universe-1 instantiation (`PLAN_K4D13.md:356`; note `audit/types.out:3,13,34` confirms `{V : Type u_1}`).
  - `k4d13/audit/AuditAxioms.lean:6-17` prints axioms for `12` theorems (transitively covering all `13` `K4D13` modules), omitting the `8` intermediate declarations listed in `PLAN_K4D13.md:343`.
  - `k4d13/audit/tamper.py:40` (`G_wall2_13to12`) searches for `"{Δ : ℕ} (hΔ : 13 ≤ Δ)"`, which matches `6` times in `K4D13/Wall2_D13.lean` and via `count=1` mutates private `strict_deficit_refute_d13` (`Wall2_D13.lean:19`) rather than public `smallT_refute_d13` (`Wall2_D13.lean:165`); `tamper.py:45` (`L_drop_hC8`) matches twice in `Main.lean` (safely mutating the first, `c8free_strongClique_le_d13`); and `tamper.py:62-82` implements `S_sorry_hamconn` (`T6a`) but omits `sorry`-propagation from `P7Free_N7`/`N9_P7Free` (`T6b`, `PLAN_K4D13.md:363`).
- **Exact Fix:** Add `#check`s and a `ULift.{1} (Fin 0)` instantiation to `k4d13/audit/AuditTypes.lean`; add surrounding theorem headers to `G_wall2_13to12` (`tamper.py:40`) and `L_drop_hC8` (`tamper.py:45`) so each pattern matches uniquely (`count == 1`); add `S_sorry_p7free` (`P7Free_N7 → N9_P7Free → Wall1_D13 → Main`) to `k4d13/audit/tamper.py`.

### `MINOR-3`: Minor Documentation Drift (`PORT_DIFF_LOG.md`, `PLAN_K4D13_ERRATA.md`, and `Δ = 14` Stability Phrasing)

- **Evidence:**
  - `k4d13/PORT_DIFF_LOG.md:19` lists `K4D13/Staircase_Realize_Low.lean (188)`, whereas the file has `186` LOC.
  - `k4d13/PLAN_K4D13_ERRATA.md:9` states `11 K4D13 modules baseline` and `E7` (`:14`) mentions `5` tools including `run_audit.py`; the final built package cleanly uses `13` `K4D13` modules (adding `P7Free_N7` and `T3_K47` splits) and `4` scripts in `k4d13/tools/` (with audits in `k4d13/audit/`).
  - `k4d13/PROOF_K4D13.md:42` and `k4d13/src/K4D13/StabilityUnique_D13.lean:105-106` label `c8free_strongClique_stability_d14` (`14 ≤ Δ`, `6 * Δ - 7 ≤ C.card`) "Linear-Gap Stability for `14 ≤ Δ`": at `Δ = 14`, `6 * 14 - 7 = 77 = 7 * (14 - 3)` has gap `0` (exact equality), while strictly positive linear gap `Δ - 14 ≥ 1` holds for `Δ ≥ 15` (the Lean statement itself is completely true and non-vacuous for all `14 ≤ Δ`).
- **Exact Fix:** Update `k4d13/PORT_DIFF_LOG.md:19` from `188` to `186`; document the final `13`-module layout and `audit/` suite in a short `k4d13/VERIFY_K4D13.md` or `README.md`; clarify in `StabilityUnique_D13.lean:105` docstring that the linear gap is `Δ - 14` (`0` at `Δ = 14`, `≥ 1` for `Δ ≥ 15`).

### `MINOR-4`: `K4D13.P7Free_N7` Peak `PassMax = 954.5 MiB` Above `950 MiB` Advisory (Passes `≤ 1,000 MiB` Cap) & `smaps_file_kb` Clean-Only Accounting

- **Evidence:**
  - `k4d13/BUILD_PROGRESS.md:74`: `K4D13.P7Free_N7` succeeded at `VmHWM = 954.5 MiB`, `ru_maxrss = 954.5 MiB`, `PassMax = 954.5 MiB`, `smaps(Rss=953.3MiB, Anon=307.4MiB, File=647.0MiB)`. This strictly satisfies the binding `≤ 1,000 MiB` ceiling (`PLAN_K4D13_ERRATA.md:18` `E9`, `45.5 MiB` headroom), though it sits `4.5 MiB` above the `950 MiB` Gate-0A advisory mark in `PLAN_K4D13.md:332`.
  - `k4d13/tools/lean_build.py:138-141`: `smaps_file_kb` sums `Private_Clean + Shared_Clean` (excluding any dirty file pages, negligible for read-only `.olean`s and not used for the `1,000 MiB` check, which enforces `max(VmHWM, ru_maxrss) ≤ 1000 MiB`).
- **Exact Fix:** Optional hardening only — if extra margin below `950 MiB` is desired on `P7Free_N7`, replace `List.ofFn` + `List.pairwise_iff_getElem` (`k4d13/src/K4D13/P7Free_N7.lean:136-143`) with a literal 7-element list `[v 0, v 1, v 2, v 3, v 4, v 5, v 6]` (matching `HamConn7.lean:267`, `862.6 MiB`), and optionally report `max(0, Rss - Anonymous)` for file-backed RSS in `lean_build.py:139`.

---

## 5. Verdict

- **Mathematical Proof & All `36` Cells:** **SOUND** (independently verified; zero counterexamples; zero hidden `Δ ≥ 14` hypotheses).
- **Headline & Bonus Lean Statements:** **EXACT & PURE MATHLIB** (anti-vacuous, sharp at `Δ = 13`, standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`native_decide`/graph-`decide`, all `72` modules `≤ 954.5 MiB ≤ 1,000 MiB`).
- **Required Fix Before Merge:** Resolve **`MAJOR-1`** (`K4D13/Arith_D13.olean` hash mismatch between `OLEAN_HASHES_build.sha256:1` and `OLEAN_HASHES_replay.sha256:1`) so `72/72` `.olean` parity holds cleanly (and address `MINOR-1`–`MINOR-3` as appropriate).

**Verdict: `ACCEPT-AFTER-FIXES`**
