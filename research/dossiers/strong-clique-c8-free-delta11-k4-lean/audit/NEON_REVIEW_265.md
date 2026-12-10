# Adversarial Peer Review — PR #265 (`STRC6/k4d11`: $C_8$-free strong clique, $k = 4$, $\Delta \ge 11$, bound $7(\Delta - 3)$)

- **Reviewer:** Independent fresh session (Gemini 4 Neon XHigh, read-only audit + independent Python checks in `/tmp/nrev265`, no `lean`/`lake`/`git` invocations).
- **Date:** 2026-12-03 PST.
- **Scope reviewed:** `k4d11/PROOF_K4D11.md`, `PLAN_K4D11.md`, `CRITIQUE_K4D11.md`, `BUILD_PROGRESS.md`, `README_NOTES.md`, `DOCS.sha256`, `CHECKS.sha256`, `replay.sh`, `replay_modules.txt`, `COMPILE_ORDER.txt`, `W70_MODULES.txt`, `audit/*`, `lean_portable/*`, `tools/*`, `checks/*`, all 105 Lean sources under `k4d11/src/K4D11/`, and reused upstream definitions/lemmas in `kglow/src/KGLow/` and `kgen/src/KGen/`.
- **Upstream boundary note:** Seven modules from `K4D12` (PR #244: `Main`, `Wall1_D12`, `W2Special`, `Cell43`, `Ex9_27`, `L7Base`, `W2aCyc`) and one lemma `K4D13.card_cross_eq_sum_extNbrs` are imported by `K4D11`; per the brief's isolation rule (`Never touch ... other STRC6 dirs`), `k4d12/` and `k4d13/` were not opened. Every `K4D12.*`/`K4D13.*` call site in `k4d11/src/K4D11/` was audited directly for argument types and any hidden $\Delta \ge 12$ assumptions.

---

## Executive Summary

- **(1) Statement fidelity:** **PASS.** `K4D11.c8free_strongClique_le_d11` (`k4d11/src/K4D11/Main_D11.lean:31-41`) and its specializations (`c8free_strongClique_le_maxDegree_d11`, `c8free_strongClique_le_fin_d11`) state the exact headline claim in pure Mathlib terms with no vacuous or extra hypotheses. Non-vacuity and exact sharpness ($56 = 7(11-3)$ at $\Delta = 11$, and $7(\Delta-3)$ for all $\Delta \ge 11$) are witnessed in `k4d11/src/K4D11/Sanity_D11.lean:25-56` and restated in plain Mathlib in `k4d11/audit/AuditTypes.lean:13-24`.
- **(2) Mathematics:** **PASS.** Every $(|U|, T)$ cell at $\Delta = 11$ ($|U| + T \le 7$), every integer inequality and Nat-subtraction edge case, every small-graph fact (`HC7-3`, `l8_23`, `lemmaB`, `c8free_10_11_le_34`, `QFin`, `Cell43S`, `Realize.c4_of_matching`), `Wall2_D11` ($d = 1$), `LemmaQ`, `Cell52`, and all **6,159** explicit-witness leaves of `W70` across 76 Lean modules were independently verified directly from the `.lean` sources in `/tmp/nrev265`. No hidden $\Delta \ge 12$ hypothesis is present at any call site.
- **(3) Lean hygiene, memory, and replay:** **FAILS FULL CERTIFICATION (2 MAJOR, 2 MINOR; 0 BLOCKING).** Source-level Lean hygiene is completely clean (0 `sorry`/`admit`/`native_decide`/`axiom`/`unsafe`/meta escapes across all 105 `K4D11` + 40 `KGLow` + 33 `KGen` files; all `decide` calls are strictly on concrete finite data; all 84 generated Lean files match their generators byte-for-byte). However:
  1. `BUILD_PROGRESS.md` is **stale for 80 downstream modules** (all 76 `W70P*` modules plus `Wall2_D11`, `Cell52`, `Main_D11`, `Sanity_D11`) after 5 upstream modules (`W70Var`, `W70Abs`, `W70Graph`, `Realize`, `Cell43S`) were edited and individually recompiled at `2026-12-01 11:01 PST`, and `k4d11/` contains **no committed `OLEAN_HASHES_build.sha256` or V1–V6 audit logs** (`AuditAxioms`, `AuditTypes`, `hygiene`, `tamper`, cold replay).
  2. `k4d11/replay.sh` omits audit/parity steps and relies on ephemeral `/tmp/K4D12` and `/tmp/K4D13` oleans, while `k4d11/lean_portable/replay_k4d11.py` has a wrong audit filename (`CheckAxioms.lean`), a `/proc` cmdline match bug (`cl[0].endswith(b'/lean')`), and no `ru_maxrss` / 1000 MiB cap enforcement.

**Verdict:** **ACCEPT-AFTER-FIXES** (details and exact fixes in §4 below).

---

## 1. Statement Fidelity Audit

Checked `k4d11/src/K4D11/Main_D11.lean:31-89`, `Sanity_D11.lean:25-56`, `audit/AuditTypes.lean:13-24`, `kgen/src/KGen/CCKP43M/Defs_A.lean:29-117`, and `kglow/src/KGLow/Sanity_HairyK.lean:183-292`:

- **Main theorem signature (`k4d11/src/K4D11/Main_D11.lean:31-41`):**
  - Universe-polymorphic finite vertex type `{V : Type*} [Fintype V]`, Mathlib `(G : SimpleGraph V) [DecidableRel G.Adj]` (required by Mathlib `G.maxDegree`; `DecidableEq V` is *not* demanded in the signature and is supplied classically inside the proof at line 47).
  - Degree hypothesis: `{Δ : ℕ} (hΔ : 11 ≤ Δ)` and `(hmax : G.maxDegree ≤ Δ)`.
  - $C_8$-freeness: `(hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)` (pure Mathlib `SimpleGraph.Walk.IsCycle`).
  - Strong clique: `(C : Finset (Sym2 V))`, `(hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)`, and `(hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)` (pure Mathlib `SimpleGraph.lineGraph` + `SimpleGraph.edist`). Bridged faithfully to `KGen.CCKP43M.IsStrongCliqueSet` via `KGen.CCKP43M.strongAdj_iff_lineGraph_edist_le_two` (`kgen/src/KGen/CCKP43M/Defs_A.lean:83-117`).
  - Conclusion: `C.card ≤ 7 * (Δ - 3)`. Since `11 ≤ Δ`, `Δ - 3 ≥ 8` has no `ℕ`-subtraction underflow; at `Δ = 11`, `7 * (11 - 3) = 56`.
- **Specializations & anti-vacuity:**
  - `c8free_strongClique_le_maxDegree_d11` (`Main_D11.lean:65-75`) sets `Δ = G.maxDegree` with `11 ≤ G.maxDegree`.
  - `c8free_strongClique_le_fin_d11` (`Main_D11.lean:78-89`) specializes to `V = Fin N`.
  - `hairyKDelta_attains_d11` (`Sanity_D11.lean:25-36`) and `boundary_k4_d11` (`Sanity_D11.lean:39-43`) instantiate the theorem on `KGLow.hairyKDelta 4 Δ`, proving exact sharpness (`edgeFinset.card = 7 * (Δ - 3)`, `maxDegree = Δ`, and `56` edges at `Δ = 11`).
  - `empty_graph_nonvacuity_d11` (`Sanity_D11.lean:46-56`) instantiates `c8free_strongClique_le_fin_d11` on `⊥ : SimpleGraph (Fin 0)` and `C = ∅`.
  - `audit/AuditTypes.lean:13-24` restates the headline in plain Mathlib without custom definitions and closes it directly with `K4D11.c8free_strongClique_le_d11`.

---

## 2. Mathematical Verification (Independent Recomputation)

### 2.1 Delegation for $\Delta \ge 12$ and Tutte–Berge Split at $\Delta = 11$
- `Main_D11.lean:42-45`: splits `12 ≤ Δ` (delegating directly to `K4D12.c8free_strongClique_le_d12`) vs `Δ = 11`.
- `Main_D11.lean:53`: `KGen.tutte_berge_exists_strongClique` (`kgen/src/KGen/UnifiedAccounting.lean:292-299`, proved from Mathlib `SimpleGraph.tutte` via `TutteBerge.lean:269-361` and `Defs.lean:149-162`) yields a Tutte–Berge barrier `U : Finset V` with `|U| + T ≤ 2*4 - 1 = 7`, where `T = compHalfSum (edgeInducedGraph G C hC_sub) U`.

### 2.2 Recomputed $(|U|, T)$ Cell Matrix at $\Delta = 11$ (Target $|C| \le 56$)
Exterior table `h_D11 = [0, 3, 10, 21, 24, 34, 42, 56]` (`Wall1_D11.lean:29-38`):
- Independently verified superadditive: $h_{11}(a) + h_{11}(b) \le h_{11}(a + b)$ for all $a, b \ge 0$ with $a + b \le 7$ (`Wall1_D11.lean:40-44`).
- Component soundness (`Wall1_D11.lean:50-75`):
  - $t \in \{0, 1, 2, 3\}$ ($n \le 2t + 1$): $\binom{2t+1}{2} = 0, 3, 10, 21$.
  - $t = 4$ ($n \in \{8, 9\}$): `l8_23` ($\le 22$ on 8 vertices, `Ex9_24.lean:134-160`) and `lemmaB` ($\le 24$ on 9 vertices, `Ex9_24.lean:169-289`).
  - $t = 5$ ($n \in \{10, 11\}$): `c8free_10_11_le_34` ($\le 31$ on 10 vertices via weak pancyclicity + Erdős–Gallai $2e \le 7 \cdot 9$, and $\le 34$ on 11 vertices via $\delta \ge 4$, 2-connectivity from $\max_{p,q \ge 5, p+q \le 12} (\binom{p}{2}+\binom{q}{2}) = 31$, and Dirac's theorem; `Ex11_34.lean:40-183`).
  - $t \in \{6, 7\}$ ($n \in \{12..15\}$): `KGLow.card_edges_le_hCPW_component` (`kglow/src/KGLow/CliquePaddedWoodall.lean:203-275`) + `woodall_thm4_c2kfree` (`kglow/src/KGLow/Woodall_Thm4.lean:333-340`), giving $h_{\text{CPW}}(4, 6) = \lfloor 13^2/4 \rfloor = 42$ and $h_{\text{CPW}}(4, 7) = \lfloor 15^2/4 \rfloor = 56$.

Recomputed trivial bound $11|U| + h_{11}(T)$ for all $36$ cells $(|U|, T)$ with $|U| + T \le 7$ (`*` marks $> 56$):

| $T \setminus |U|$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **0** | 0 | 11 | 22 | 33 | 44 | 55 | **66\*** | **77\*** |
| **1** | 3 | 14 | 25 | 36 | 47 | **58\*** | **69\*** | — |
| **2** | 10 | 21 | 32 | 43 | 54 | **65\*** | — | — |
| **3** | 21 | 32 | 43 | 54 | **65\*** | — | — | — |
| **4** | 24 | 35 | 46 | **57\*** | — | — | — | — |
| **5** | 34 | 45 | 56 | — | — | — | — | — |
| **6** | 42 | 53 | — | — | — | — | — | — |
| **7** | 56 | — | — | — | — | — | — | — |

Exact set of 7 hard cells ($> 56$) and how Lean closes each:
1. **$(3, 4)$ (57):** `wall1_T_ge_4_d11` (`Wall1_D11.lean:397-405`). $|C| \ge 57$ forces $e(H - U) = 24$; `exists_dense7_comp_of_t4_ge_24` (`Wall1_D11.lean:265-329`) extracts a 7-set $K$ disjoint from $U$ carrying $\ge 16$ edges of $C$ (either a 7-vertex component with $\ge 21$ edges, or a $K_7$ inside a 9-vertex component via `lemmaB`; non-3/4 compositions give $\le 20$ edges). `CellGen.cell_gen` (`CellGen.lean:68-157`) yields $|C| \le e(H - U) + 7|U| + 11 \le 24 + 21 + 11 = 56$, contradiction.
2. **$(4, 3)$ (65):** `wall1_T_eq_3_d11` (`Wall1_D11.lean:415-447`) + `Cell43S.sparse43` (`Cell43S.lean:95-219`):
   - $e(H - U) \le 12$: $44 + 12 = 56$.
   - $e(H - U) \ge 16$: `exists_dense7_comp_of_t3_ge_16'` (`Wall1_D11.lean:332-380`) extracts a 7-set $K$ carrying all $\ge 16$ edges of $H - U$. `cell_gen` splits: non-pendant gives $|C| \le 21 + 28 = 49 \le 56$; pendant gives $e(H - U) \le |C[K]| \le 16$ (`cin_pendant`) and $|C| \le 16 + 28 + 11 = 55 \le 56$.
   - $13 \le e(H - U) \le 15$: `Cell43S.sparse43`. From $|C| \ge 57$, $\sum_{x \in U} n_x \ge 36 + |F|$ and $n_x \le 8 + d_F(x)$, forcing $|F| \ge 4$ (so $e(G[U]) \le 2$) and $n_x \ge 12 + d_F(x) - |F| \ge 12 - \binom{3}{2} = 9$ for all $x \in U$. The 42-leaf tree (`Cell43S.lean:136-218`, independently verified) closes every 4-vertex graph via $\ge 3$ edges (`three_edges`, 20 leaves), an $F$-$C_4$ (`c4F`, 6 leaves), or `c4P` (16 leaves: a 4-cycle $abcd$ with $b \not\sim c, c \not\sim d, d \not\sim a, a \not\sim c$, realizing $ab$ via $|R(a, c) \cap R(b, c)| \ge 7 + 7 - \deg(c) \ge 3$ inside $N(c)$ and the remaining 3 steps via $|R| \ge 7$). Cleanly resolves CRITIQUE E5 without needing $S = 0$.
3. **$(5, 0)$ (55), $(5, 1)$ (58), $(5, 2)$ (65):** `Cell52.cell52_refute` (`Cell52.lean:32-117`) handles all $|U| = 5, T \le 2$:
   - $|C \text{ avoid } U| \le 7$: `Acct.w5_refute` (`Acct.lean:113-151`). Forces $|F| \ge 5 + \sum s_x$ and $n_x \ge 6$ (`scoreF ≤ 5`) for all $x \in U$, hence staircase-valid with $2|F| \ge 10 > (7 - 5)(5 - 1) = 8$, closed by `stair_contra` at $\Delta = 11$.
   - $|C \text{ avoid } U| \ge 8$: $8 \le e(H - U) \le h_{11}(T) \le 10$. `QExists.exists_Q` (`QExists.lean:26-78`) extracts a 5-set $Q$ disjoint from $U$ carrying $\ge 8$ edges of $C$. Accounting gives $\sum n_x \ge 37 + |F|$, $n_x \le 7 + d_F(x)$, and `hn3`: $n_x \ge 3$ for every $x \in U$ (since $n_\ell \le 2 \implies |F| \ge 7 + d_F(\ell) > d_F(\ell) + 6$, `Cell52.lean:63-69`).
     - If $G[U]$ has a 2-path $x - y - z$ ($x \ne z$): `LemmaQ.lemmaQ` (`LemmaQ.lean:103-154`) + `QClose` + `QTrans` + `QFin` (81 leaves: 15 `qp3_fin5`, 27 `qp4_fin5`, 39 `qh_fin5`, all independently verified from Lean source and brute-forced over all $K_5$ minus $\le 2$ edges). Every subcase (`|A_x| ≥ 3`, `|A_z| ≥ 3`, distinct $a \in W_x, c \in W_z$, or $W_x = W_z = \{a\}$) closes a simple $C_8$ via `close3`/`close4`/`close5` (`QClose.lean:103-156`) and `cover3` (`QClose.lean:70-100`).
     - If $G[U]$ is a matching: every $d_F(x) \ge 3$, so at most one vertex has $n_x \le 5$ (two would force $|F| \ge 12 > 10$, `Cell52.lean:87-98`); four vertices with $n \ge 6$ span a complement $C_4$ (`Realize.c4_of_matching`, 23 leaves, independently verified), closing a $C_8$ via $|R| \ge 4$.
   - CRITIQUE E1 SAT relaxation (`checks/qsat.py:7-84`) was also audited: representing each $x \in U$ by up to $m$ vertices of $W(x)$ inside a pool $P$ of size $5m$ is a sound relaxation (induced degrees $\le 11$, strong adjacency between disjoint $C$-edges is preserved in $G[U \cup Q \cup P]$, and lazy $C_8$ blocking clauses only forbid genuine $C_8$s). The Lean proof does not rely on `qsat.py`.
4. **$(6, 0)$ (66), $(6, 1)$ (69):** `Wall2_D11.wall2_U6_d11` (`Wall2_D11.lean:51-98`) + `Wall2_Case2_D11` + `Wall2_Case2L_D11` + `Arith_D11` ($d = 1, \delta = 0$):
   - $b = 0$: `baseZ 4 11 0 1 = 6 > (7 - 6)(6 - 1) = 5` (`Wall2_D11.lean:40-48`).
   - $b \ge 1$: `case2_mstar_le_d11` (`Wall2_Case2L_D11.lean:23-30`) has no `ℕ`-subtraction trap at $\Delta = 11$ because $\max(5, 7 - 2j) = 5$ in both `ℕ` and `ℤ` for all $j \ge 1$. Independently verified `arith2a_d11` ($\text{lowerZ} \ge 3 > 2 \ge (m-j)(m-j-1)$ for all $m \le 2$) and `arith2b_d11` ($\text{lowerZ} > (1+b)(5-b)$ for all $m \ge 3$) across every valid $(b, j)$.
5. **$(7, 0)$ (77):** `W70Graph.w70_refute` (`W70Graph.lean:129-208`) $\to$ `W70Abs.w70_abs` (`W70Abs.lean:42-71`) $\to$ `W70P{2..7}_*`:
   - `no3T_master_ineq` at $k = 4, \Delta = 11, d = 0, \delta = 0$ (`baseZ 4 11 0 0 = 2`) gives $1 + \sum s_x \le |F|$, which with $n_x + s_x = 5 + d_F(x)$ yields $h_1: 36 + |F| \le \sum n_i$ and $h_{2,i}: n_i \le 5 + d_F(i)$ (`W70Graph.lean:134-208`). All 21 pairs in $h_1$ and all $7 \times 6$ incident pairs in $h_{2,0}..h_{2,6}$ in `W70Defs.lean` and `W70Abs.lean` were programmatically verified exact.
   - `w70Closes_of_graph` (`W70Graph.lean:49-92`) bridges `W70Closes` to `KGLow.c2k_of_simpleCycle_2k_list` (`kglow/src/KGLow/Staircase_Expand.lean:242-380`) + `KGLow.common_neighbors_ge_of_nonadj_sharp` (`kglow/src/KGLow/Step5Bipartite_Sharp.lean:233-265`): $t + 3 \le n$ at both ends of the $t$-th $F$-step gives $|R| \ge t + 1$.
   - $p \le 1$ is refuted directly by arithmetic (`W70Abs.lean:64-71`): $\sum n_i \le 35 + d_F(0) \le 35 + |F| < 36 + |F|$.
   - For $p \in \{2, \dots, 7\}$, an independent Python verifier in `/tmp/nrev265/verify_generated_lean.py` parsed all **20** variants in `W70Var.lean` and all **368** theorems across all **76** `W70P*` `.lean` files directly (without trusting `.pkl` files) and verified every single split and leaf:
     - $p = 2$: 11 infeas + 4 cyc = 15; $p = 3$: 84 + 196 = 280; $p = 4$: 84 + 1319 = 1403; $p = 5$: 11 + 1046 = 1057; $p = 6$: 1 + 1152 = 1153; $p = 7$: 1 + 2250 = 2251.
     - Total: **192 infeasible + 5,967 explicit-cycle = 6,159 leaves**, 0 failures; max 100 leaves/module (`W70P6_08.lean`), max 50 leaves/theorem (`W70P5_04.lean:w70_p5_ggfggg`).

### 2.3 Check for Hidden $\Delta \ge 12$ Hypotheses
Every call to an imported lemma from `K4D12`, `K4D13`, `KGLow`, or `KGen` inside `k4d11/src/K4D11/*.lean` was inspected:
- `K4D12.c8free_strongClique_le_d12` (`Main_D11.lean:43`) is invoked strictly under `h12 : 12 ≤ Δ`.
- `K4D12.stair_contra` (`Wall2_D11.lean:47`, `Wall2_Case2_D11.lean:81`, `Acct.lean:150`) is invoked at `Δ = 11` (discharging its threshold `7 ≤ Δ` by `decide`/`omega`), *not* `KGLow.c2k_of_staircase_simpleCycle_2k` (which requires `4*k - 2 ≤ Δ`, i.e., `14 ≤ Δ`).
- `KGLow.no3T_master_ineq` (`W70Graph.lean:134`, `Wall2_D11.lean:37`) and `KGLow.no3T_subset_compl_bound` (`Wall2_Case2L_D11.lean:71`) only require `3 ≤ k` and `k ≤ Δ` (`4 ≤ 11`).
- All remaining `K4D12`/`K4D13`/`KGLow`/`KGen` lemmas (`card_filter_avoid_le_delGraph`, `no_outer_np`, `pend_clique`, `outer_big`, `two_big`, `d8`, `lemma7A_P6`, `lemma7A_AH`, `c8_of_vertices`, `common_neighbors_ge_of_nonadj_sharp`, `c2k_of_simpleCycle_2k_list`, `erdos_gallai_cycle_edges_le`, `dirac_two_connected_cycle`, `pancyclic_le_cycle_of_edges_gt`, `woodall_thm4_c2kfree`, `card_edges_le_hCPW_component`) are completely independent of $\Delta$.

---

## 3. Lean Hygiene, Memory Measurement, and Replay Audit

- **Forbidden tokens & escapes:** Comment-aware scan over all **105** `k4d11/src/K4D11/*.lean` files (plus **40** `kglow/src` and **33** `kgen/src` files) found **0** occurrences of `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `skipKernelTC`, `ofReduceBool`, `ofReduceNat`, `csimp`, `elab`, `syntax`, `macro`, `initialize`, `run_cmd`, `opaque`, or `partial`.
- **`decide` usage:** All 6,716 lines containing `decide` across `k4d11/src/K4D11/` were enumerated and categorized:
  - `W70P*`: 310 `hP/hX` `Fin 7` bounds + 5,967 concrete `List (Fin 7)` `Nodup` proofs.
  - `HC7S_*`: 94 concrete `List (Fin 7)` `Nodup` proofs + 169 concrete `List (Sym2 (Fin 7))` `Nodup` proofs.
  - Other 25 modules (176 lines): `QFin` concrete `Fin 5` path/`Sym2` `Nodup` (81 leaves), `W70Var` concrete `Fin L` list `Nodup`/lengths, `Nat.choose` on constants `4..7`, `3 ≤ 4`, `h_D11` on `Fin 8`, `baseZ`/`lowerZ` after `interval_cases`.
  - **Zero** `decide` calls over `SimpleGraph` or graph families.
- **`set_option` directives:** Only standard linter suppressions (`linter.unusedVariables`, `linter.unusedTactic`, `linter.unreachableTactic`, `linter.unusedSectionVars`, `linter.unusedSimpArgs`, `linter.unnecessarySeqFocus`); no kernel/typechecker/maxHeartbeats/maxRecDepth overrides.
- **Generator parity:** Re-running copies of `tools/gen_hc7.py`, `gen_q5.py`, `gen_w70.py`, and `gen_s43.py` in `/tmp/nrev265/gen_test` reproduced all **84** generated `.lean` files byte-for-byte (0 diffs), and `gen_s43.py`'s tree is an exact substring of `Cell43S.lean`.
- **Topological order & coverage:** `replay_modules.txt` lists all 105 `k4d11/src/K4D11/*.lean` modules uniquely in valid topological order; `Main_D11` transitively imports 104 modules (all except `Sanity_D11`), and `Sanity_D11` transitively imports all 105.
- **Memory measurement & cap ($\le 1000$ MiB):** `tools/compile_k4d11.py` delegates to `lean_build.run_lean_once`, which runs Lean via `run_low_lean_candidate_v3.sh` inside an isolated `os.fork()`, polls `/proc/<lean_pid>/status` (`VmHWM`) + `smaps_rollup` every 50 ms, records `PassMax = max(VmHWM, ru_maxrss)`, and exits `rc=2` on `PassMax > 1000 MiB` (`compile_k4d11.py:347-349`). In `BUILD_PROGRESS.md`, all 105 kept modules have `rc=0` with max `VmHWM = PassMax = 965.4 MiB` (`K4D11.W70P4_15`, line 39). The discarded 1287.2 MiB initial `W70P3_00` run (`BUILD_PROGRESS.md:15`) and the guard's anon-only trigger are transparently documented in `README_NOTES.md:3-9`. However, see **MAJOR-1** and **MAJOR-2** below regarding staleness after the `11:01` edits and portable replay gaps.

---

## 4. Findings

### BLOCKING

None. (Statement fidelity, mathematics, decision-tree completeness, and source-level Lean hygiene have zero blocking defects.)

---

### MAJOR

#### MAJOR-1 — Stale downstream build log (`BUILD_PROGRESS.md`) after `2026-12-01 11:01` edits, and missing committed V1–V6 audit artifacts
- **Evidence:**
  - `k4d11/BUILD_PROGRESS.md:138-144`: `K4D11.Main_D11` (line 138, `10:09:25 PST`) and `K4D11.Sanity_D11` (line 139, `10:09:26 PST`) were built *before* five upstream modules were edited at `2026-12-01 11:01:15 PST` (`W70Var.lean`, `W70Abs.lean`, `W70Graph.lean`, `Realize.lean`, `Cell43S.lean`) and recompiled individually (`BUILD_PROGRESS.md:140-144`, `11:01:30–40 PST`).
  - As a result, 9 direct import edges (and **80** downstream modules total: all 76 `W70P2_00..W70P7_26` modules last logged `2026-11-30 20:34–20:41 PST`, plus `Wall2_D11`, `Cell52`, `Main_D11`, and `Sanity_D11` last logged `2026-12-01 10:08–10:09 PST`) were **not** recompiled in `BUILD_PROGRESS.md` after their dependencies changed.
  - Although the `11:01` edits only added `set_option linter.unusedSimpArgs false` / `linter.unnecessarySeqFocus false`, `W70P4_15` sits at `965.4 MiB` (`BUILD_PROGRESS.md:39`, 34.6 MiB below the 1000 MiB ceiling), and no post-edit full build confirms all 105 modules stay $\le 1000$ MiB together.
  - Furthermore, despite `k4d11/PLAN_K4D11.md:8,35` requiring V1–V6 and `k4d11/replay.sh:29` emitting `$OUT/OLEAN_HASHES_replay.sha256`, the `k4d11/` tree contains **no** committed `OLEAN_HASHES_build.sha256` manifest (unlike `kglow/OLEAN_HASHES_build.sha256`), no committed `VERIFY_K4D11.md` / `BUILD_REPORT.md`, and no recorded stdout/results from `audit/AuditAxioms.lean` (`#print axioms`), `audit/AuditTypes.lean`, `audit/hygiene.sh`, or `audit/tamper.py`.
- **Exact fix:**
  1. Run a fresh cold replay of all 105 modules via `k4d11/replay.sh /tmp/k4d11_replay_final` on the current `.lean` sources, confirming `rc=0` and `PassMax ≤ 1000 MiB` on every module.
  2. Run `audit/AuditAxioms.lean` and `audit/AuditTypes.lean` (`--no-olean`), `audit/hygiene.sh`, and `audit/tamper.py` against that cold-replay output; verify every `#print axioms` lists only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx` / `Lean.ofReduceBool`, and all 17 tamper edits are rejected + all 3 sorry-propagation tests propagate `sorryAx` to `K4D11.c8free_strongClique_le_d11`.
  3. Commit `k4d11/OLEAN_HASHES_build.sha256` (verified byte-identical against a second cold replay), update `k4d11/BUILD_PROGRESS.md` with the coherent post-edit build (and fix line 1 header `# K4D13 Lean Build Progress` $\to$ `# K4D11 Lean Build Progress`), and commit a `k4d11/VERIFY_K4D11.md` capturing V1–V6 outputs.

#### MAJOR-2 — `k4d11/replay.sh` omits audit/parity verification, and `k4d11/lean_portable/replay_k4d11.py` has memory-measurement & filename defects
- **Evidence:**
  - `k4d11/replay.sh:1-30`: compiles the 105 modules and writes `$OUT/OLEAN_HASHES_replay.sha256` (line 29), but never compares `$OUT/OLEAN_HASHES_replay.sha256` against a committed build manifest and never invokes `audit/AuditAxioms.lean`, `audit/AuditTypes.lean`, or `audit/hygiene.sh`. It also depends on ephemeral `/tmp/K4D12/olean` and `/tmp/K4D13/{olean,kglow_olean,kgen_olean}` (`replay.sh:22-23`), and `tools/compile_k4d11.py:11-13` imports `gen_setup` and `lean_build` from hardcoded `/workspace/research/STRC6/k4d13/tools`.
  - `k4d11/lean_portable/replay_k4d11.py:6`: docstring names `CheckAxioms.lean`, whereas the file in `k4d11/audit/` is `AuditAxioms.lean`.
  - `k4d11/lean_portable/replay_k4d11.py:27`: `if not cl or not cl[0].endswith(b'/lean') ...` silently records `0.0 MiB` whenever `--lean lean` (without a `/` prefix) is passed.
  - `k4d11/lean_portable/replay_k4d11.py:20-31,62-79`: polls `/proc` every 50 ms with no fork-isolated `RUSAGE_CHILDREN` `ru_maxrss` fallback (so sub-50 ms peaks can be missed) and never enforces the `≤ 1000 MiB` per-module cap (unlike `tools/compile_k4d11.py:347-349`).
- **Exact fix:**
  1. In `k4d11/replay.sh`, after line 29:
     - Diff `$OUT/OLEAN_HASHES_replay.sha256` against `$R/k4d11/OLEAN_HASHES_build.sha256` (`diff -u`).
     - Compile `audit/AuditAxioms.lean` and `audit/AuditTypes.lean` (`--no-olean`) against `$OUT/olean`, save their outputs to `$OUT/AuditAxioms.out` and `$OUT/AuditTypes.out`, and assert no `sorryAx` or `Lean.ofReduceBool` appears.
     - Run `"$R/k4d11/audit/hygiene.sh"`.
  2. In `k4d11/lean_portable/replay_k4d11.py`:
     - Line 6: change `CheckAxioms.lean` $\to$ `AuditAxioms.lean`.
     - Line 27: replace `not cl[0].endswith(b'/lean')` with `os.path.basename(cl[0]) != b'lean'`.
     - Lines 62–79: measure `max(vmhwm_kb, ru_maxrss_kb)` via an isolated fork (as in `kglow/tools/lean_build.py:147-237`), error if unmeasured (`0 KiB`), and add a `--max-vmhwm-mib` (default `1000.0`) hard fail check.

---

### MINOR

#### MINOR-1 — `k4d11/audit/hygiene.sh` regex misses Lean 4 `module`-mode `public axiom` and undercounts multi-`decide` lines
- **Evidence:**
  - `k4d11/audit/hygiene.sh:7`: `^\s*(private |protected )?axiom\b` does not match `public axiom`, `meta axiom`, `noncomputable axiom`, or `@[...] axiom` declarations (all valid in Lean 4 `module` files), nor `Lean.ofReduceNat`, `@[csimp]`, `opaque`, or `partial`. (Our independent scan confirmed 0 occurrences of all of these across all 105 `K4D11` files.)
  - `k4d11/audit/hygiene.sh:10`: `grep -c '\bdecide\b'` counts matching *lines* (6,716) rather than *occurrences* (e.g., `W70Var.lean:27,37,...,217` each contain two `(by decide)` calls on one line).
- **Exact fix:** In `k4d11/audit/hygiene.sh:7`, replace `^\s*(private |protected )?axiom\b` with `\baxiom\b|Lean\.ofReduceNat|@\[csimp|\bopaque\b|\bpartial\b`; on line 10, replace `grep -c '\bdecide\b' $F | awk -F: '{s+=$2} END {print s}'` with `grep -o '\bdecide\b' $F | wc -l`.

#### MINOR-2 — Documentation arithmetic typos, stale status notes, and minor script copy-paste leftovers
- **Evidence:**
  1. `k4d11/PROOF_K4D11.md:136`: writes `Pendant: |C avoid U| = 16, |C| ≤ 16 + 40 = 56.` At $\Delta = 11$, $7|U| + \Delta = 28 + 11 = 39$, so the actual bound (and what Lean proves in `Wall1_D11.lean:413,439-447` and `CellGen.lean:72`) is $|C| \le 16 + 39 = 55$ (`40 = 28 + 12` is a stale $\Delta = 12$ carry-over).
  2. `k4d11/PROOF_K4D11.md:27` and `k4d11/CRITIQUE_K4D11.md:26`: both state `19 '2b' sub-cases (d=0 ⇒ |U|=7) and 'case1' d=2,T=2`. Running `checks/wall2_arith_d11.py` yields **19 failures total** = **18** `'2b'` sub-cases at `(d=0, T=0)` plus **1** `'case1'` at `(d=2, T=2)`.
  3. `k4d11/PROOF_K4D11.md:14`: cites `KGLow ... + Staircase_Realize_Low, valid Δ ≥ 7`. `KGLow` has only `KGLow.Staircase_Realize` (which requires `4 * k - 2 ≤ Δ`, `kglow/src/KGLow/Staircase_Realize.lean:48`); the $\Delta \ge 7$ staircase closure actually used in `Wall2_D11.lean:47`, `Wall2_Case2_D11.lean:81`, and `Acct.lean:150` is `K4D12.stair_contra` from `K4D12.W2Special`.
  4. `k4d11/PROOF_K4D11.md:3-4,80` and `k4d11/PLAN_K4D11.md:25-35`: still state that the Lean build is "in progress" / "Not yet written: Lemma Q ... Main_D11, Sanity_D11", and `PROOF_K4D11.md:80` cites a non-existent `LOG.md 21:10 PST` (the discarded 1287.2 MiB `W70P3_00` run is documented in `README_NOTES.md:3-8`).
  5. `k4d11/BUILD_PROGRESS.md:1,102`: header reads `# K4D13 Lean Build Progress` instead of `# K4D11 Lean Build Progress`; line 102 records `754.41s` wall time for `K4D11.HC7Base` without noting runner/gate wait.
  6. `k4d11/CHECKS.sha256:1-28`: matches all 28 listed files (28/28, and `DOCS.sha256` matches 3/3), but omits the 8 rev-3 W70 tree artifacts in `k4d11/checks/` (`w70tree_gen.py`, `w70tree_verify.py`, `w70tree_p2.pkl`..`w70tree_p7.pkl`).
  7. `k4d11/audit/tamper.py:5-6,51,59`: docstring cites `compile_k4d12.py` and `Star5 / Lemma 7A` instead of `compile_k4d11.py` and `LemmaQ / HC7Fin / W70Graph`; `D_cycle8to9` and `L_drop_hC8` match twice in `Main_D11.lean` (relying on `replace(..., 1)` hitting `c8free_strongClique_le_d11` first).
  8. `k4d11/src/K4D11/CellGen.lean:85,104`: stale comment `-- |C_{UK}| ≤ 28` and local name `hout12` (the proof itself is parametric in `U.card` and `D`).
- **Exact fix:** Correct the four numbers/references in `PROOF_K4D11.md` (lines 3–4, 14, 27, 80, 136), `CRITIQUE_K4D11.md` (line 26), and `PLAN_K4D11.md` (lines 25–35) and refresh `DOCS.sha256`; add the 8 `w70tree_*` files to `CHECKS.sha256`; fix `BUILD_PROGRESS.md:1`; update `audit/tamper.py:5-6` and include one extra context line in `D_cycle8to9`/`L_drop_hC8` so every `T` target matches uniquely; optionally rename `hout12` and update the comment in `CellGen.lean:85,104` before the final cold replay.

---

## 5. Independent Python Checks Run (in `/tmp/nrev265`)

All checks were executed under `nice -n 19 timeout 600` with `ulimit -v 1500000`:
1. `/tmp/nrev265/check_math_and_hygiene.py`: recomputed all 36 $(|U|, T)$ cells at $\Delta = 11$, `h_D11` superadditivity, `Arith_D11` ($d = 1$) + Wall-2 failure counts ($d \in \{0, 1, 2\}$), exact brute-force verification of `HC7-3` (all labeled $|M| \le 3$), `QFin` (`qp3`, `qp4`, `qh`, `indep3` on all $K_5$ minus $\le 2$ edges), `Ex11_34` two-sides bound ($\le 31$), `Cell43S` (all 64 4-vertex graphs with $\le 2$ edges), `Cell52` matching $\implies \overline{G} \supseteq C_4$, `DOCS.sha256` (3/3), `CHECKS.sha256` (28/28), and `replay_modules.txt` topological order & transitive reachability from `Main_D11` (104) / `Sanity_D11` (105). **All PASS.**
2. `/tmp/nrev265/verify_generated_lean.py`: parsed directly from `.lean` source text and verified every split and leaf of all 76 `W70P*` modules + 20 `W70Var` variants (368 theorems, 192 infeas + 5,967 cyc = 6,159 leaves), `HC7Fin` + `HC7S_0..3` (169 `miss4` + 94 path = 263 leaves), `QFin` (15 + 27 + 39 = 81 leaves), and `Cell43S` (20 + 6 + 16 = 42 leaves). **All PASS.**
3. `/tmp/nrev265/audit_lean_and_build.py` & `/tmp/nrev265/audit_scripts_and_details.py`: comment-aware strict hygiene scan across 105 `K4D11` + 40 `KGLow` + 33 `KGen` files (0 forbidden tokens), full `decide` classification (6,716 lines, 0 over graphs), `Realize.c4_of_matching` direct Lean tree check (23 leaves), `W70Defs`/`W70Abs` pair-sum verification, `is_module()` check (0 failures), `audit/tamper.py` pattern check, `BUILD_PROGRESS.md` staleness & memory-cap audit, and byte-for-byte generator parity in `/tmp/nrev265/gen_test` (84/84 generated `.lean` files match with 0 diffs).

---

## 6. Verdict

**`ACCEPT-AFTER-FIXES`**

The headline theorem statement, mathematical proof, finite case analyses, and source-level Lean hygiene of PR #265 are solid and independently verified. Before acceptance/merge, resolve **MAJOR-1** (run a clean post-edit cold replay of all 105 modules confirming `rc=0` and `PassMax ≤ 1000 MiB`, run `AuditAxioms`/`AuditTypes`/`hygiene`/`tamper`, and commit `OLEAN_HASHES_build.sha256`, refreshed `BUILD_PROGRESS.md`, and `VERIFY_K4D11.md`) and **MAJOR-2** (add parity + audit checks to `replay.sh` and fix the filename, `/proc` binary match, and `ru_maxrss`/1000 MiB cap checks in `lean_portable/replay_k4d11.py`), together with **MINOR-1** and **MINOR-2**.
