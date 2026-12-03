# Independent Adversarial Critique: $C_8$-Free Strong-Clique Bound at $\Delta \ge 13$ (`STRC6/k4d13/`)

- **Reviewer:** Fresh independent adversarial session (`BRIEF_K4D13CRIT.md`)
- **Date:** 2026-11-30 (PST)
- **Targets Audited:**
  - [PROOF_K4D13.md](file:///workspace/research/STRC6/k4d13/PROOF_K4D13.md) (`sha256: 492c1f05028bf0afd0ad5a19cc2f69d47505b1626082fce139722a62a77eb878`, **OK**)
  - [PLAN_K4D13.md](file:///workspace/research/STRC6/k4d13/PLAN_K4D13.md) (`sha256: fc55083ff536fffddbab92e955cb76c24bf5c52ec43798998c74167db24d1dd1`, **OK**)
- **Read-Only Context Verified:**
  - `STRC6/kglow/{KGLOW.md, PROOF_R1.md, PLAN_KGL_ERRATA.md, CRITIQUE_KGL.md, VERIFY_KGL.md}` (all `.sha256` verified **OK**)
  - Frozen sources in `STRC6/kglow/src/KGLow/` (`40` files) and `STRC6/kgen/src/KGen/` (`33` files), plus `STRC6/kglow/tools/` and `/tmp/mlp.txt`.
- **Methodology:** Independently re-derived every lemma, cell bound, inequality, and stability/uniqueness argument from scratch; verified all algebra, small-graph theorems, PySAT CEGAR extremal bounds, and adversarial counterexample searches via standalone Python/SymPy/NetworkX/PySAT scripts in `/tmp/k4d13crit/` (run strictly under `ulimit -v 1500000`, `nice -n 19`, `timeout 600`); directly inspected every reused `KGen`/`KGLow` Lean file for exact signatures, visibility (`public` vs `private`), hidden `Δ`/`threshR1` hypotheses, `ℕ`-subtraction underflows, import closures, and memory/LOC realism.

---

## Executive Summary of Findings

- **Core Mathematical Result:** **SOUND.** Every one of the `36` $(|U|, T)$ cells at $\Delta \ge 13$, the conceptual `HamAvg` proofs of $\mathrm{ex}(7, P_7) = 15 \implies \mathrm{ex}(9, C_8) \le 29$ and Hamilton-connectedness of all 7-vertex graphs with $|E| \ge 19$, the 7-vertex dense-core dichotomy, the $K_{4,7}$ refutation of $(|U| = 4, T = 3, |E(H-U)| = 18, |C| = 70)$, all 3-mode Wall 2 arithmetic identities, linear-gap stability for $\Delta \ge 14$, exact-equality stability at $\Delta = 13$, and exact extremal uniqueness for all $\Delta \ge 13$ are mathematically valid, with **zero** counterexamples found.
- **Issues Found Before Build (`1 BLOCKING`, `2 MAJOR`, `5 MINOR`):**
  - **`BLOCKING-1`** (`PROOF_K4D13.md` §1.3, §6.2, §8; `PLAN_K4D13.md` §3.2, §4.2, §5.2): `K4D13.Staircase_Realize_Low` weakens `(hΔ : 4 * k - 2 ≤ Δ)` to `(hΔ : 2 * k - 1 ≤ Δ)` (`7 ≤ Δ` at `k = 4`) while claiming zero `ℕ`-subtraction underflow and byte-identical compilation of `KGLow/Staircase_Realize.lean` lines 55–188. **Provably false:** `KGLow.IsStaircaseValid` (`KGLow/Staircase_Realize.lean:21`) writes `Δ - 2 * k + 2` (parsed as `(Δ - 2 * k) + 2`), which underflows in `ℕ` at `Δ = 2 * k - 1` to `0 + 2 = 2 ≠ 1`, making line 170 `omega` **unprovable** for every `k ≥ 3`. **Exact 1-token fix:** change `(hΔ : 2 * k - 1 ≤ Δ)` to **`(hΔ : 2 * k ≤ Δ)`** (`8 ≤ Δ` at `k = 4`, still `5` below `13`).
  - **`MAJOR-1`** (`PLAN_K4D13.md` §4.1–§4.2, §5.2 #4): `K4D13.Dense7_Core` does not transitively import `KGLow.No3T_Accounting`, despite Lemma 5.3 (`t3_u4_e18_eq70_absurd`) citing `KGLow.No3T_Accounting.card_edgeFinset_add_inducedEdges_le_delGraph`; moreover `card_cross_eq_sum_extNbrs` is `private` in `KGLow/No3T_Accounting.lean:141`, and mentioning `delGraph.edgeFinset` requires `section ClassicalBridge`. Clean fix provided (recommended: pure-decidable `C_out` formulation using public `KGLow.No3T_Compl` — zero `Classical` in `Dense7_Core`).
  - **`MAJOR-2`** (`PLAN_K4D13.md` §4.1–§4.2 #7, §5.2 #7): `K4D13.Wall2_D13` cannot call any `threshR1`/`4k-2`-gated Wall 2 dispatcher in `KGLow` and must re-implement `~414` LOC of `KGLow` (`Staircase_Ham` L104–194 + `Staircase_Case2Lower` + `Staircase_Case2a` + `Staircase_Case2b` + `Staircase_Case2` + `Staircase_Refute`, which `KGLow` split into 5 modules under `E8` to stay `≤ 1,000 MiB`!) across 3 modes in a single planned `~255`-LOC file (realistic monolithic size `~340–400` LOC, threatening both the `≤ 395` LOC and `≤ 1,000 MiB` caps). **Exact fix:** pre-split `#7` into `K4D13.Wall2_Case2_D13` (`~165–185` LOC) + `K4D13.Wall2_D13` (`~165–185` LOC).
  - **`MINOR-1`–`MINOR-5`**: Exact `Staircase_Realize_Low` port-diff tags (`open KGLow`, delete `def IsStaircaseValid`, rename theorem); `KGLow.Staircase_Arith.int_sq_nonneg` is `private` (`:16`); `Wall1_D13` realistic LOC (`~310–355` vs `~245`, keep R2 split ready); tooling copy/parity details (`compile_kglow.py`, `run_audit.py`, `DEFAULT_PROGRESS_MD` rewrite, path-prefix subset normalization vs `kglow/OLEAN_HASHES_build.sha256`); minor Table 2.1/3.1 counts and defining submodule citations.

---

## Part 1. Line-by-Line Mathematical Audit (`PROOF_K4D13.md`)

All calculations below were independently recomputed from scratch in `/tmp/k4d13crit/audit_math_cells_and_ineq.py` and `/tmp/k4d13crit/audit_small_graphs_and_sat.py` (never trusting any table or identity in `PROOF_K4D13.md`).

### 1.1 Independent Recomputation of All 36 $(|U|, T)$ Cells ($|U| + T \le 7$) at $\Delta = 13$ and $\Delta \ge 14$

There are $\sum_{u=0}^7 (8 - u) = 36$ integer pairs $(|U|, T)$ with $|U| \ge 0$, $T \ge 0$, $|U| + T \le 7$. Independently partitioning all `36` cells confirms `100%` mutual exclusivity and exhaustiveness:

| Regime | Exact Cell Set | Count | Independent Bound at $\Delta = 13$ (vs `70`) | Independent Stability Margin ($\Delta = 13$ eq. / $\Delta \ge 14$ stab. `|C| ≥ 6Δ - 7`) | Audit |
|---|---|---:|---|---|---|
| **Wall 1A ($T \in \{4,5,6,7\}$)** | `(0..3, 4)`, `(0..2, 5)`, `(0..1, 6)`, `(0, 7)` | `10` | $T=4: 3\cdot 13 + 29 = 68$ (`-2`); $T=5: 2\cdot 13 + 39 = 65$ (`-5`); $T=6: 13 + 42 = 55$ (`-15`); $T=7: 56$ (`-14`) | Strict refutation: $(7-T)\Delta + h_{13}(T) + T(\Delta - 13) + 2 \le 7(\Delta - 3)$ for all $\Delta \ge 13$; since $T \ge 4 \ge 1$, refutes $|C| + (\Delta - 13) \ge 7(\Delta - 3) + 1$ with slack $\ge 2 + 3(\Delta - 13)$ | **SOUND** |
| **Wall 1B ($T = 3, |U| \le 3$)** | `(0,3), (1,3), (2,3), (3,3)` | `4` | $\le 3\cdot 13 + 21 = 60$ (`-10`) | At $\Delta = 13$: $-10$; at $\Delta \ge 14$: $(6\Delta - 7) - (3\Delta + 21) = 3\Delta - 28 \ge 14 > 0$ | **SOUND** |
| **Wall 1B ($T = 3, |U| = 4$)** | `(4, 3)` | `1` | Split on $|E(H - U)| \le 18$ (`≤ 70`, eq. refuted by $K_{4,7}$ Lem. 5.3) vs $\ge 19$ (unique $7$-vert component $U'$: either $G[U'] = K_7 \implies \le 70$, or $|C| \le 6\Delta - 12 = 66$) | At $\Delta = 13$: $|E|\le 18 \implies \le 69$; $|E|\ge 19, G[U'] \neq K_7 \implies \le 66$; only 5-prop $K_7$ core survives. At $\Delta \ge 14$: $4\Delta + 18 \le (6\Delta - 7) - 3$, $6\Delta - 12 = (6\Delta - 7) - 5$; only 5-prop $K_7$ core survives | **SOUND** |
| **Strict-Deficit ($T \le 2, |U| \le 4$)** | `{0..4} × {0..2}` | `15` | $\le 4\cdot 13 + 10 = 62$ (`-8`) | Exact diff $7(\Delta - 3) - (4\Delta + 10 + (\Delta - 13) + 8) = 2(\Delta - 13) \ge 0$; refutes both $\Delta = 13$ eq. and $\Delta \ge 14$ stab. | **SOUND** |
| **Wall 2 ($T \le 2, |U| \in \{5,6,7\}$)** | `(5, 0..2), (6, 0..1), (7, 0)` | `6` | Coarse $T \le d \in \{0,1,2\}$ Staircase: min margins `+4` ($b=0$), `+5` ($b \ge 1, m \ge 3$), $L \ge 26 > 2$ ($m \le 2$) | Min margins at $\Delta = 13, \delta = 1$: `+2` ($b=0, d=2$), `+3` ($b=1, d=0, m=6$), $L \ge 24 > 2$ ($m \le 2$). Only $(d=0, T=0, b=0, G[U]=K_7)$ survives! | **SOUND** *(after `BLOCKING-1` `2k ≤ Δ` fix)* |
| **Total** | **All $|U| + T \le 7$** | **`36`** | **Every cell $\le 70$** | **Only a 5-property $K_7$ core survives!** | — |

Verification of `KGLOW.md` §C discrepancies noted in `PROOF_K4D13.md` §1.3:
- **Confirmed** `KGLOW.md` §C.2 line 278 error at $n = 9, d_{\max} = 7$: `KGLow.K4_PathFree.two_mul_card_edges_le_of_no_path` at $\ell = 7, n = 7$ only gives $\lfloor 35/2 \rfloor = 17$, yielding $7 + 17 + 7 = 31$ (not $29$). `PROOF_K4D13.md` genuinely closes this gap by proving exact $\mathrm{ex}(7, P_7) = 15$.
- **Confirmed** `h_cpw(4, 0..7) = [0, 3, 10, 21, 32, 39, 42, 56]` from `KGLow/CliquePaddedWoodall_Core.lean:24–28` and superadditivity of `h_13 = [0, 3, 10, 21, 29, 39, 42, 56]` across all `36` ordered pairs `(a, b)` with `a + b ≤ 7` (tight positive pairs: `(1, 5), (3, 3), (5, 1)`).
- **Error caught in §1.3 item 4 (line 73):** The claim that `KGLow.Staircase_Realize` only requires `2 * k - 1 ≤ Δ` with zero `ℕ`-subtraction underflow is **FALSE** (see `BLOCKING-1` below).

### 1.2 Small-Graph Theorem I: $\mathrm{ex}(7, P_7) = 15 \implies \mathrm{ex}(9, C_8) \le 29$ (`PROOF_K4D13.md` §3) — **SOUND**

1. **Lemma 3.1 ($\mathrm{ex}(7, P_7) = 15$ via `HamAvg`, lines 96–119):**
   - Handshaking: $\sum_{a \neq b} w(a, b) = 2|E(J)| \ge 32$.
   - `KGen.HamAvg.weighted_cycle_ham_avg` (`n = 7`): $6 \sum_{\pi \in S_7} \operatorname{hamWt}(w, \pi) = 7! \sum_{a \neq b} w(a, b) \ge 7! \cdot 32 > 6 \cdot (7! \cdot 5)$.
   - Canceling `6 > 0` yields $\exists \pi_0 \in S_7$ with $\operatorname{hamWt}(w, \pi_0) \ge 6$ (note: correctly uses strict averaging via `weighted_cycle_ham_avg` rather than non-strict `exists_hamWt_ge_of_sum_ge`, which would require $6 \cdot 6 = 36 \le 32$).
   - Since each term $s_i \in \{0, 1\}$, at most $1$ index $i_0 \in \mathrm{Fin}\ 7$ has $s_{i_0} = 0$; starting at $(i_0 + 1) \bmod 7$ traverses $6$ edges $k_t \neq i_0$ ($0 \le t \le 5$), giving a $7$-vertex simple path.
   - **Independent Exhaustive Check (`/tmp/k4d13crit/audit_small_graphs_and_sat.py`):** Checked all `1,044` non-isomorphic 7-vertex atlas graphs: exact $\mathrm{ex}(7, P_7) = 15$, unique extremal graph $K_6 \sqcup K_1$ (degree sequence `[0, 5, 5, 5, 5, 5, 5]`); all `40` graphs with $|E| \ge 16$ constructively produce a valid $P_7$ via Lemma 3.1's `HamAvg` extraction.
2. **Theorem 3.2 ($\mathrm{ex}(9, C_8) \le 29$, lines 125–149):**
   - Case 1 ($\Delta(K) \le 6$): $2|E(K)| \le 6 \cdot 9 = 54 \implies |E(K)| \le 27 \le 29$.
   - Case 2 ($\exists v, d := \deg_K(v) \ge 7$): looplessness + $n \le 9 \implies d \in \{7, 8\}$ and $r := |R| \le 8 - d \in \{0, 1\}$.
   - Neighborhood $K[N]$ is $P_7$-free because prepending $v \notin N$ to any $7$-vertex path $(x_0, \dots, x_6)$ in $K[N]$ yields a simple $C_8$ in $K$ (since $v x_0, x_6 v \in E(K)$).
   - Subcase 2a ($d = 7, r \le 1$): $|E(K[N])| \le 15$ (Lemma 3.1), $dr \le 7$, $\binom{r}{2} = 0 \implies |E(K)| \le 7 + 15 + 7 + 0 = 29$.
   - Subcase 2b ($d = 8, r = 0$): `KGLow.K4_PathFree.two_mul_card_edges_le_of_no_path` at $\ell = 7$ gives $2|E(K[N])| \le 5 \cdot 8 = 40 \implies |E(K[N])| \le 20 \implies |E(K)| \le 8 + 20 + 0 + 0 = 28 \le 29$.
   - **Independent PySAT CEGAR Check:** Confirmed exact $\mathrm{ex}(7, C_8) = 21$ (SAT `0.00s`), $\mathrm{ex}(8, C_8) = 22$ (SAT `0.00s`, `e = 23` UNSAT `0.03s`), and $\mathrm{ex}(9, C_8) = 24$ (SAT `0.02s`, `e = 25` UNSAT in `1,941` iters / `15.42s`).

### 1.3 Small-Graph Theorem II: Hamilton-Connectedness & 7-Vertex Dense Core Dichotomy (`PROOF_K4D13.md` §4) — **SOUND**

1. **Lemma 4.1 (lines 158–167):** Complement has $0, 1, 2$ edges $\implies$ exact `4` isomorphism classes ($K_7$, $K_7 - e$, $K_7 - P_3$, $K_7 - 2K_2$) with labeled counts $1 + 21 + 105 + 105 = 232$ and distinct degree sequences. Verified.
2. **Theorem 4.2 (Uniform Directed-`HamAvg` Hamilton-Connectedness for $|E| \ge 19$, lines 175–223):**
   - Verified `KGen.HamAvg.weighted_cycle_ham_avg` (`KGen/HamAvg.lean:143`) accepts **arbitrary** non-symmetric $w : \mathrm{Fin}\ n \to \mathrm{Fin}\ n \to \mathbb{N}$ ($n \ge 2$).
   - Verified Step 1 handshaking identity $\sum_{a \neq b} w(a, b) = \sum_{r \in R} \deg_K(r)$ (using undirectedness, looplessness, and disjointness of $\{u\}, \{v\}, R$).
   - Verified Step 2 bound $\sum_{r \in R} \deg_K(r) = 2|E(K)| - \deg_K(u) - \deg_K(v) \ge 38 - 12 = 26 > 25 = 5 \cdot 5$.
   - Verified Step 3–4 extraction: $\exists \pi_0 \in S_6$ with $\operatorname{hamWt}(w, \pi_0) \ge 6$; since $w \le 1$, all `6` terms equal `1`; rotating to $k_0 = \pi_0^{-1}(0)$ yields a valid simple $7$-vertex $(u, v)$-path.
   - **Independent Exhaustive Check:** Checked ALL `232` labeled 7-vertex graphs with $|E| \ge 19$ across all `42` ordered pairs $(u, v)$ (`9,744 / 9,744` pairs): exact identity $\sum w = \sum_{r \in R} \deg(r)$ holds on every pair, minimum $\sum w = 26$, theoretical lower bound $\ge (144 \cdot 26 - 720 \cdot 5) / 6 = 24$ paths verified, and exact minimum distinct $(u, v)$-paths $= 36$ (attained on $K_7 - P_3$; $K_7 - 2K_2$ has min $48$). Also confirmed that all `5` non-isomorphic 7-vertex graphs with $|E| = 18$ are Hamilton-connected, while Theorem 4.2's averaging step cleanly stops at `19` (`2 * 18 - 12 = 24 < 25`, matching Tamper Test T4).
3. **Corollary 4.3 & Theorem 4.4 (lines 229–270):**
   - Corollary 4.3: prepending $w \notin U'$ with `2` neighbors $u, v \in U'$ to Theorem 4.2's $7$-vertex path in $K_0 \le G[U']$ gives a simple $C_8$ in $G$. **SOUND.**
   - Theorem 4.4(1) (every $e \in C$ meets $U'$): $|A| \le 2 \implies |Z| = |U' \setminus A| \ge 5 \implies \binom{|Z|}{2} \ge 10 > 2 \ge \binom{7}{2} - |C_{\mathrm{in}}(U')|$; hence $\exists xy \in C_{\mathrm{in}}(U')$ inside $Z$, at line-graph distance $> 2$ from $ab$, contradicting strong-cliquehood. **SOUND.**
   - Theorem 4.4(2): Case A ($G[U'] = K_7$) gives all 5 stability properties and $|C| \le 21 + 7(\Delta - 6) = 7(\Delta - 3)$. Case B ($G[U'] \neq K_7$, non-edge $xy$ in $U'$): Corollary 4.3 gives $|S_x^{\mathrm{ext}}(U') \cap S_y^{\mathrm{ext}}(U')| = 0$, so `KGLow.Step5Bipartite_Sharp.common_neighbors_ge_of_nonadj_sharp` (`KGLow/Step5Bipartite_Sharp.lean:233`, no `Δ` hypothesis!) yields $\min(|N_x^{\mathrm{ext}}(U')|, |N_y^{\mathrm{ext}}(U')|) \le 2$. WLOG $|N_x^{\mathrm{ext}}(U')| \le 2$; since $d_x \le 5$ and $|N_u^{\mathrm{ext}}(U')| + d_u \le \Delta$ for $u \in U' \setminus \{x\}$, summing + handshaking on $G[U']$ yields $|C| + |E(G[U'])| \le 6\Delta + 7 \implies |C| \le 6\Delta - 12$. (Note: $|C_{\mathrm{in}}(U')| \ge 19$ on $7$ vertices automatically forces $\Delta \ge \Delta(G) \ge 6$.) **SOUND.**

### 1.4 Wall 1 ($T \ge 4$ and $T = 3$, `PROOF_K4D13.md` §5) — **SOUND**

- **Lemma 5.1 & Proposition 5.2 (Wall 1A, $T \in \{4, 5, 6, 7\}$):** Verified component bounds (`t ≤ 3`: trivial; `t = 4`: Thm. 3.2 `≤ 29`; `t ∈ {5,6,7}`: `KGLow.CliquePaddedWoodall.card_edges_le_hCPW_component` with `woodall_thm4_c2kfree`), superadditivity (`36/36` pairs), and exact slack $13T - h_{13}(T) - 21 \in \{2, 5, 15, 14\} \ge 2$ plus $T(\Delta - 13) \ge 4(\Delta - 13)$. **SOUND.**
- **Lemma 5.3 ($K_{4,7} \supseteq K_{4,4}$ refutation at $|U| = 4, |E(H-U)| \le 18, |C| \ge 70, \Delta = 13$):** Verified double-counting forces $|E(G[U])| = 0$ and $|N_u^{\mathrm{ext}}(U)| = |S_u^{\mathrm{ext}}(U)| = 13$ for all $u \in U$. Applying `common_neighbors_ge_of_nonadj_sharp` ($k = 4$) to $u_0$ and each of the $3$ vertices $u \in U \setminus \{u_0\}$ gives $|S_{u_0}^{\mathrm{ext}}(U) \setminus S_u^{\mathrm{ext}}(U)| \le 2$, so union bound yields $|\bigcap_{u \in U} S_u^{\mathrm{ext}}(U)| \ge 13 - 6 = 7 \ge 4$, producing a $C_8$ via `KGen.Step5Bipartite.complete_bipartite_isCycle_two_mul` (`KGen/Step5Bipartite.lean:109`). **SOUND.**
- **Proposition 5.4 (Wall 1B, $T = 3$):** Verified all 3 cases (`|U| ≤ 3`, `|U| = 4 ∧ |E(H-U)| ≤ 18`, `|U| = 4 ∧ |E(H-U)| ≥ 19`). Verified all `14` vertex-size realizations of partitions of $T = 3$ (`(3)`, `(2, 1)`, `(1, 1, 1)`): the ONLY realization with $\ge 19$ edges is a unique component $c_0$ with $|V(c_0)| = 7$ (all other components having $t_c = 0$, $|E(c)| = 0$), and $5T = 15 < 19$ uniformly kills $\max t_c \le 2$. Applying Theorem 4.4 to $U' = V(c_0)$ closes bound, $\Delta = 13$ uniqueness, and $\Delta \ge 14$ stability simultaneously. **SOUND.**

### 1.5 Strict-Deficit, Wall 2 Arithmetic, and Stability/Uniqueness (`PROOF_K4D13.md` §§6–8) — **SOUND (WITH `BLOCKING-1` ON §6.2)**

- **Lemma 6.1 (Strict-Deficit, $T \le 2, |U| \le 4$):** Verified symbolically in SymPy (residual `0`). **SOUND.**
- **Lemma 6.2 (`Staircase_Realize_Low`, lines 391–405):** **HAS `BLOCKING-1`** on the stated lower bound `Δ ≥ 2k - 1` (`7 ≤ Δ` at `k = 4`) vs. Lean's `KGLow.IsStaircaseValid` ceiling `Δ - 2 * k + 2 = (Δ - 2 * k) + 2` (see Part 3 `BLOCKING-1`). At `Δ ≥ 2k` (`8 ≤ Δ` at `k = 4`), completely sound with zero `ℕ`-subtraction discrepancy!
- **Lemma 6.3 & Proposition 6.4 (Wall 2 Arithmetic & Core, $d \in \{0, 1, 2\}$, Modes A1 / Eq13 / Stab14):**
  - Independently verified all `11` polynomial identities in SymPy with exact residual `0`.
  - Independently tested all integer tuples across `Δ ∈ [13, 40]`, all 3 modes (`A1`, `Eq13`, `Stab14`), `d ∈ {0, 1, 2}`, `0 ≤ b ≤ 7 - d`, `0 ≤ j ≤ 7 - d - b`: **0 failures**, exact worst-case margins match §8 verbatim (`b = 0`: `+4` A1 / `+2` Eq13 at `d = 2`, `+5` Stab14 at `d = 1`; `Case 2a`: `L ≥ 26` at `δ₀ = 0`, `L ≥ 24` at `δ₀ = 1` vs `≤ 2`; `Case 2b`: `+5` A1 & Stab14 / `+3` Eq13 at `d = 0, b = 1, j ∈ {0, 1}`).
  - Confirmed `Δ = 12` genuinely fails Wall 2 at `(b = 0, d = 2: 8 ≤ 8)` and `(Case 2b, d = 0, b = 2, j = 1: 8 ≤ 8)` (validating Tamper Test T2).
  - Confirmed `case2_mmax_int` (`((max (Δ - 8 + 2) (Δ - 4 - 2*j) : ℕ) : ℤ) = max (Δ - 6) (Δ - 4 - 2*j)`) holds with zero `ℕ`-subtraction discrepancy for all `Δ ≥ 8` and all `j ≥ 0` (including `j = 5, 6` where `Δ - 4 - 2*j` underflows to `0` in `ℕ` while `Δ - 6 ≥ 2` dominates in both `ℕ` and `ℤ`).
- **Theorems 1, 2, 3 Assembly (§7):** Verified exhaustive $T$-dispatch (`T ≥ 4`, `T = 3`, `T ≤ 2`), Mode Stab14 (`6Δ - 7` has no `ℕ` underflow for `Δ ≥ 14`, equals `77` at `Δ = 14`), Mode Eq13 (`Δ = 13, |C| = 70`), and extremal equality forcing into `KGLow.StabilityUnique_Iso.iso_hairyKDelta_of_structure` (`KGLow/StabilityUnique_Iso.lean:30`, requires `3 ≤ k` and `2 * k - 1 ≤ Δ`, satisfied at `k = 4, 13 ≤ Δ`). Confirmed ambient $G$ can carry extra non-$C$ edges between leaves of the *same* core vertex without violating $C_8$-freeness or Theorems 2–3, explaining why Theorem 3 correctly states isomorphism on `(SimpleGraph.fromEdgeSet C).induce {v | ∃ w, s(v, w) ∈ C}`. **SOUND.**

### 1.6 Independent Adversarial Counterexample Hunt at $\Delta = 13$ (`/tmp/k4d13crit/`)

Ran exact DFS $C_8$-freeness + exact PySAT RC2 MaxSAT $\omega'_2(G)$ across:
- Positive control $H_{4, 13}$ (`56` vertices, `70` edges, $\Delta = 13$): confirmed $C_8$-free and $\omega'_2(H_{4, 13}) = 70$.
- Structured $K_7$-free sweeps at $\Delta = 13$: dense cores $K_7 - e$, $K_7 - P_3$, $K_7 - 2K_2$, $K_7 - K_3$, $K_7 - K_{1,3}$ with shared neighbors and $K_{a,b}$ leaf bridges (noting that even a single $K_{1,1}$ bridge between leaves of $K_7 - e$'s non-edge creates a $C_8$), generalized $K_a \vee (K_w \sqcup \overline{K_x}) + \text{hairs}$ ($a + w \le 6$), block-cliques $K_p \cdot_r K_q + \text{hairs}$, plus `120` random & seeded ($K_6$, $K_7 - e$, $K_7 - K_3$, $K_{3, 10}$) maximal $C_8$-free graphs + pendant hairs.
- **Result:** **0 counterexamples** ($\omega'_2(G) \le 70$ everywhere; best $K_7$-free graph found reached $\omega'_2 = 63 < 70$, attained by hairy $K_6$ and $K_7 - e$ with $8$ hairs on one missing endpoint and $7$ each on the $5$ remaining vertices).

---

## Part 2. Lean 4 Formalization Plan Audit (`PLAN_K4D13.md`)

Audited directly against frozen `STRC6/kgen/src/KGen/` (`33` files), `STRC6/kglow/src/KGLow/` (`40` files), `STRC6/kglow/tools/`, `STRC6/{kgen,kglow}/OLEAN_HASHES_build.sha256`, `STRC6/kglow/VERIFY_KGL.md`, and `/tmp/mlp.txt` via `/tmp/k4d13crit/audit_lean_plan.py` and direct line-by-line inspection.

### 2.1 Public Statement Fidelity & `E1`/`E5` Hygiene — **SOUND**

- **Headline theorems (`K4D13.Main`, §1.1):** `c8free_strongClique_le_d13`, `c8free_strongClique_le_maxDegree_d13`, and `c8free_strongClique_le_fin_d13` are 100% pure Mathlib (`SimpleGraph`, `Fintype`, `DecidableRel G.Adj`, `maxDegree`, `Walk.IsCycle`, `edgeSet`, `lineGraph.edist`), universe-polymorphic (`{V : Type*}`), zero `[DecidableEq V]`, zero `open scoped Classical`, zero `ℕ`-subtraction underflow (`13 ≤ Δ ⟹ Δ - 3 ≥ 10`).
- **Sharpness & non-vacuity (`K4D13.Sanity_HairyK`, §1.2):** `hairyKDelta_attains_d13`, `boundary_k4_d13` (`KGLow.hairyKDelta 4 13`: `70` edges on `56` vertices, `maxDegree = 13`), and `empty_graph_nonvacuity_d13` directly instantiate `K4D13.c8free_strongClique_le_maxDegree_d13` / `_fin_d13` and reuse `KGLow.Sanity_HairyK.{hairyKDelta, instDecidableRelHairyKDelta, hairyKDelta_sharp}` (`KGLow/Sanity_HairyK.lean:46,52,183`, requiring `3 ≤ k` and `2 * k - 1 ≤ Δ`, both satisfied at `k = 4, 13 ≤ Δ`).
- **Stability & uniqueness (`K4D13.StabilityUnique_D13`, §1.3):** `[DecidableEq V]` appears ONLY on `c8free_strongClique_stability_d14` and `c8free_strongClique_stability_d13_eq` (`E1`); `c8free_strongClique_unique_d13` uses pure Mathlib `SimpleGraph.fromEdgeSet (C : Set (Sym2 V))` with zero `[DecidableEq V]` (`E1`/`E5`); `6 * Δ - 7` (`14 ≤ Δ ⟹ 6 * Δ ≥ 84 > 7`) and `Δ - 6` (`≥ 8`) never underflow in `ℕ`.

### 2.2 Complete Upstream Symbol, Signature, Visibility, and `Δ`-Hypothesis Audit (`KGen` + `KGLow`)

Every reused upstream declaration cited in `PROOF_K4D13.md` and `PLAN_K4D13.md` was grepped and verified directly in source:

| Upstream Declaration | Verified `file:line` | Visibility | `Δ` / `k` Hypotheses (Checked at `k = 4, Δ = 13`) | Status |
|---|---|---|---|---|
| `KGen.IsC2kFree` | `kgen/src/KGen/Defs.lean:25` | `public` | none | **OK** |
| `KGen.CCKP43M.IsStrongCliqueSet` | `kgen/src/KGen/CCKP43M/Defs_A.lean:34` | `public` | none | **OK** |
| `KGen.CCKP43M.strongAdj_iff_lineGraph_edist_le_two` | `kgen/src/KGen/CCKP43M/Defs_A.lean:83` | `public` | none | **OK** |
| `KGen.CCKP43M.list_to_isCycle` | `kgen/src/KGen/CCKP43M/Defs_B.lean:143` | `public` | `3 ≤ L.length` | **OK** |
| `KGen.delGraph`, `compHalfSum`, `card_edgeFinset_delGraph_eq_sum_components` | `kgen/src/KGen/TutteBergeEasy.lean:22,27,217` | `public` | none *(re-exported by `TutteBerge`/`UnifiedAccounting`)* | **OK** (`MINOR-5`) |
| `KGen.tutte_berge_exists_strongClique` | `kgen/src/KGen/UnifiedAccounting.lean:292` | `public` | `3 ≤ k` | **OK** |
| `KGen.card_filter_avoid_U_le`, `card_edgeFinset_le_of_decomp` | `kgen/src/KGen/UnifiedAccounting.lean:265,351` | `public` | none | **OK** |
| `KGen.weighted_cycle_ham_avg`, `sum_erase_adj` | `kgen/src/KGen/HamAvg.lean:143,202` | `public` | `2 ≤ n, 0 < n`, arbitrary non-symm `w` | **OK** |
| `KGen.complete_bipartite_isCycle_two_mul` | `kgen/src/KGen/Step5Bipartite.lean:109` | `public` | `3 ≤ k`, `k ≤ A.card`, `k ≤ B.card`, `Disjoint A B` | **OK** |
| `KGLow.WoodallThm4Prop`, `hCPW` | `kglow/src/KGLow/CliquePaddedWoodall_Core.lean:19,24` | `public` | `Fin n` (`Type 0`); `hCPW 4 (5..7) = [39, 42, 56]` | **OK** (`MINOR-5`) |
| `KGLow.card_edges_le_hCPW_component` | `kglow/src/KGLow/CliquePaddedWoodall.lean:203` | `public` | `3 ≤ k`, `WoodallThm4Prop k`, `t ≤ 2*k - 1` | **OK** |
| `KGLow.woodall_thm4_c2kfree` | `kglow/src/KGLow/Woodall_Thm4.lean:333` | `public` | `3 ≤ k`, `4 * k - 3 ≤ n` | **OK** |
| `KGLow.IsSimplePathList`, `card_filter_mem_edgeFinset_eq_degree` | `kglow/src/KGLow/K4_PathSplit.lean:21,29` | `public` | none *(re-exported by `K4_PathFree`)* | **OK** (`MINOR-5`) |
| `KGLow.two_mul_card_edges_le_of_no_path` | `kglow/src/KGLow/K4_PathFree.lean:126` | `public` | `2 ≤ ℓ` | **OK** |
| `KGLow.common_neighbors_ge_of_nonadj_sharp` | `kglow/src/KGLow/Step5Bipartite_Sharp.lean:233` | `public` | `3 ≤ k`, no `Δ` hyp | **OK** |
| `KGLow.extGNbrs`, `degInU`, `slackE`, `scoreF`, `completeEdges`, `complEdges`, `card_extNbrs_add_scoreF_eq`, `mem_completeEdges`, `two_mul_inducedEdges_eq_sum_degInU`, `two_mul_inducedEdges_add_complEdges` | `kglow/src/KGLow/No3T_Compl.lean:25,30,40,46,52,56,69,86,219,232` | `public` | none | **OK** |
| `KGLow.card_edgeFinset_add_inducedEdges_le_delGraph` | `kglow/src/KGLow/No3T_Accounting.lean:104` | `public` (`ClassicalBridge`) | none *(NOT imported by planned `Dense7_Core`!)* | **`MAJOR-1`** |
| `KGLow.card_cross_eq_sum_extNbrs` | `kglow/src/KGLow/No3T_Accounting.lean:141` | **`private`** | — | **`MAJOR-1`** |
| `KGLow.no3T_master_ineq`, `no3T_subset_compl_bound` | `kglow/src/KGLow/No3T_Accounting.lean:188,274` | `public` | `3 ≤ k`, `k ≤ Δ`, `d ≤ k - 1` (`4 ≤ 13`, `d ≤ 2 ≤ 3`) | **OK** |
| `KGLow.baseZ`, `betaStarZ`, `lowerZ`, `stability_shift_ge` | `kglow/src/KGLow/Staircase_Arith.lean:80,85,87,126` | `public` | `stability_shift_ge` has NO lower bound on `Δ₀` | **OK** |
| `KGLow.int_sq_nonneg` | `kglow/src/KGLow/Staircase_Arith.lean:16` | **`private`** | — *(cited in `PLAN_K4D13.md` L304)* | **`MINOR-2`** |
| `KGLow.sortRel`, `c2k_of_simpleCycle_2k_list` | `kglow/src/KGLow/Staircase_Expand.lean:24,242` | `public` | `3 ≤ k`, `1 ≤ n`, no `Δ` hyp | **OK** |
| `KGLow.IsStaircaseValid` | `kglow/src/KGLow/Staircase_Realize.lean:20–21` | `public` | writes `Δ - 2 * k + 2 = (Δ - 2 * k) + 2` | **`BLOCKING-1`** |
| `KGLow.c2k_of_staircase_simpleCycle_2k` | `kglow/src/KGLow/Staircase_Realize.lean:46–48` | `public` | `4 * k - 2 ≤ Δ` *(versioned copy needs `2 * k ≤ Δ`, NOT `2 * k - 1 ≤ Δ`!)* | **`BLOCKING-1`** |
| `KGLow.exists_simpleCycle_2k_of_strict_avg` | `kglow/src/KGLow/Staircase_Ham.lean:21` | `public` | `3 ≤ k`, `3 ≤ m ≤ 2*k - 1`, no `Δ` hyp | **OK** |
| `KGLow.prefix_partition` | `kglow/src/KGLow/Staircase_Case2Lower.lean:48` | `public` | none *(note `case2_lowerZ_bound` L80 requires `threshR1 k ≤ Δ`!)* | **OK** (`MAJOR-2`) |
| `KGLow.hairyKDelta`, `instDecidableRelHairyKDelta`, `hairyKDelta_sharp` | `kglow/src/KGLow/Sanity_HairyK.lean:46,52,183` | `public` | `3 ≤ k`, `2 * k - 1 ≤ Δ` | **OK** |
| `KGLow.iso_hairyKDelta_of_structure` | `kglow/src/KGLow/StabilityUnique_Iso.lean:30` | `public` | `3 ≤ k`, `2 * k - 1 ≤ Δ` | **OK** |

### 2.3 Transitive Upstream Closure, DAG Acyclicity, Kernel Cost, and Memory/LOC Realism

1. **Exact Frozen Upstream Closure Verified (`21` `KGen` + `38` `KGLow` = `59` Modules):**
   Independently computed the transitive closure of the `10` planned `K4D13` modules from actual `import` lines (`/tmp/k4d13crit/audit_lean_plan.py`):
   - `KGen`: exact `21` modules, identical to `KGLow`'s reused `21`-module `KGen` closure (`Matches kglow's 21 KGen set? True`).
   - `KGLow`: exact `38` modules (every `KGLow` module **except** `KGLow.Stability_Parametric` and `KGLow.StabilityUnique`; note `K4D13.Main` pulls `27` `KGLow` modules, `K4D13.Sanity_HairyK` pulls `10` more via `KGLow.Sanity_HairyK → KGLow.Main`, and `K4D13.StabilityUnique_D13` adds `KGLow.StabilityUnique_Iso`).
   - Exact Mathlib `.olean + .ir` disk closures verified to `0.01 MiB`: Tier A (`Arith_D13`) = `112.22 MiB` (`632` mods); Tier B2 (`HamConn7`, `N9_P7Free`) = `787.83 MiB` (`2,707–2,709` mods); Tier C1 (`Staircase_Realize_Low`) = `787.73 MiB` (`2,730` mods); Tier C2 (`#4, #5, #7–#10`) = `787.91 MiB` (`2,729–2,774` total mods including `K4D13.*`; see `MINOR-5`).
2. **DAG Acyclicity & Gate 0A Choice:**
   - Strictly acyclic topological order `#1 → #10` (remains acyclic after the `MAJOR-2` pre-split of `Wall2_D13`).
   - **Gate 0A choice (`#1 HamConn7`, `#2 N9_P7Free`, `#3 Staircase_Realize_Low` + `59`-module frozen parity)** is optimal: it empirically validates both small-graph `HamAvg` modules AND the highest-RSS module (`Staircase_Realize_Low`, anchored at `KGLow.Staircase_Realize` `897.5 MiB`) before any downstream work starts.
3. **Kernel-Cost & Hygiene Realism for Small-Graph Proofs (`HamConn7`, `N9_P7Free`, `Wall1_D13`):**
   - **Zero `native_decide`**, **zero `Mathlib.Tactic.*`**, **zero large `decide`**, **zero `sorry`**.
   - Neither `HamConn7` nor `N9_P7Free` enumerates graphs or `Equiv.Perm (Fin n)` in the kernel: both invoke the purely algebraic identity `KGen.weighted_cycle_ham_avg`, and literal fixed-length 7-element lists make `Nodup` and `IsChain` tiny (`~12–15` lines). `h_D13_superadd` uses only a tiny `Fin 8 × Fin 8` (`64`-pair) `decide` identical to `KGLow.K4_KST_N15.h_K4_superadd` (`K4_KST_N15.lean:36–37`, `828.0 MiB`).
   - Projected `PassMax` for `HamConn7` (`805–855 MiB`), `N9_P7Free` (`810–860 MiB`), and `Arith_D13` (`240–330 MiB`) are completely realistic under the locked `≤ 1,000 MiB` `TOTAL VmRSS` cap.
   - **HOWEVER**, `K4D13.Wall2_D13` (`#7`) is severely under-estimated in LOC/RSS as a single module (`MAJOR-2`), and `K4D13.Wall1_D13` (`#5`) is realistically `~310–355` LOC rather than `~245` LOC (`MINOR-3`).

---

## Part 3. Actionable Finding Registry (`1 BLOCKING`, `2 MAJOR`, `5 MINOR`)

### `BLOCKING-1`: `ℕ`-Subtraction Underflow at `Δ = 2 * k - 1` Breaks `K4D13.Staircase_Realize_Low` Line 170 (`omega`)

- **Locations:**
  - [PROOF_K4D13.md](file:///workspace/research/STRC6/k4d13/PROOF_K4D13.md#L72-L73) (§1.3 item 4), [lines 391–405](file:///workspace/research/STRC6/k4d13/PROOF_K4D13.md#L391-L405) (Lemma 6.2), [line 487](file:///workspace/research/STRC6/k4d13/PROOF_K4D13.md#L487), [line 567](file:///workspace/research/STRC6/k4d13/PROOF_K4D13.md#L567) (§8 row 12).
  - [PLAN_K4D13.md](file:///workspace/research/STRC6/k4d13/PLAN_K4D13.md#L208) (§3.2 `PORT_DIFF_LOG`), [line 252](file:///workspace/research/STRC6/k4d13/PLAN_K4D13.md#L252) (Table 4.2 #3), [line 291](file:///workspace/research/STRC6/k4d13/PLAN_K4D13.md#L291) (§5.2 #3), [line 307](file:///workspace/research/STRC6/k4d13/PLAN_K4D13.md#L307) (§5.2 #7).
- **Root Cause:** Frozen [KGLow/Staircase_Realize.lean:20–21](file:///workspace/research/STRC6/kglow/src/KGLow/Staircase_Realize.lean#L20-L21) defines:
  ```lean
  def IsStaircaseValid {V : Type*} (k Δ : ℕ) (f : V → ℕ) {m : ℕ} (u : Fin m → V) : Prop :=
    ∀ a : Fin m, f (u a) ≤ max (Δ - 2 * k + 2) (Δ - k - 2 * (m - 1 - a.1))
  ```
  In Lean 4 `ℕ` arithmetic, `Δ - 2 * k + 2` is left-associative: `(Δ - 2 * k) + 2` (NOT `Δ - (2 * k - 2)`!). When `Δ = 2 * k - 1` (e.g. `k = 4, Δ = 7`), truncated subtraction yields `(Δ - 2 * k) + 2 = 0 + 2 = 2`, whereas `Δ - (2 * k - 2) = 1`. Consequently, in [KGLow/Staircase_Realize.lean:163–170](file:///workspace/research/STRC6/kglow/src/KGLow/Staircase_Realize.lean#L163-L170), at `t = 2` (`t / 2 = 1`, `k = 4, Δ = 7`):
  - `hmax` gives `scoreF ≤ max 2 (7 - 4 - 2) = 2`,
  - `heq` (`extNbrs.card + scoreF = 7`) only gives `5 ≤ extNbrs.card`,
  - while the goal on line 164 is `min (2 * 4 - 2) (4 + 2) = 6 ≤ extNbrs.card` (`5 < 6`)!
  Independently verified in `/tmp/k4d13crit/audit_math_cells_and_ineq.py` that `Δ = 2 * k - 1` produces a concrete counterexample to line 170 `omega` for **every** `k ≥ 3`. Contrary to `PLAN_K4D13.md` lines 208 & 291, `K4D13.Staircase_Realize_Low` **will fail to compile in Gate 0A** if `hΔ` is weakened to `2 * k - 1 ≤ Δ`.
- **Exact Fix:**
  1. In `K4D13.Staircase_Realize_Low` (line 48), weaken `(hΔ : 4 * k - 2 ≤ Δ)` to **`(hΔ : 2 * k ≤ Δ)`** (`8 ≤ Δ` at `k = 4`, still `5` below `13`!). Under `2 * k ≤ Δ`, `(Δ - 2 * k) + 2 = Δ - (2 * k - 2)` holds identically in `ℕ` with zero underflow, `k + 2 * (t / 2) ≤ 2 * k - 1 < Δ` holds for all `t < k`, and every `omega` in lines 55–188 of `KGLow/Staircase_Realize.lean` genuinely compiles byte-identically!
  2. Update `PROOF_K4D13.md` §1.3 item 4, Lemma 6.2 (lines 391, 399–401, 487), and §8 row 12 (line 567) and `PLAN_K4D13.md` lines 208, 252, 291, 307 to state `2 * k ≤ Δ` (`8 ≤ Δ` at `k = 4`, margin `+5` at `Δ = 13`).

### `MAJOR-1`: `K4D13.Dense7_Core` Missing `KGLow.No3T_Accounting` Import, Private `card_cross_eq_sum_extNbrs`, and `ClassicalBridge` Mismatch

- **Locations:** [PLAN_K4D13.md lines 229–230, 253, 293–296](file:///workspace/research/STRC6/k4d13/PLAN_K4D13.md#L229-L296); [PROOF_K4D13.md line 323](file:///workspace/research/STRC6/k4d13/PROOF_K4D13.md#L323).
- **Root Cause:**
  1. `PLAN_K4D13.md` Table 4.2 #4 assigns Lemma 5.3 (`t3_u4_e18_eq70_absurd`) to `K4D13.Dense7_Core` with direct imports `K4D13.HamConn7`, `KGLow.Step5Bipartite_Sharp`, `KGLow.No3T_Compl`, `KGen.Step5Bipartite`. None of these transitively imports `KGLow.No3T_Accounting`, yet `PROOF_K4D13.md` line 323 invokes `KGLow.No3T_Accounting.card_edgeFinset_add_inducedEdges_le_delGraph`.
  2. `card_cross_eq_sum_extNbrs` is **`private`** at [KGLow/No3T_Accounting.lean:141](file:///workspace/research/STRC6/kglow/src/KGLow/No3T_Accounting.lean#L141), even though `Dense7_Core` needs `|C_cross| = ∑_{u ∈ U'} |N_u^{ext}|` in both Theorem 4.4 and Lemma 5.3.
  3. If `t3_u4_e18_eq70_absurd` mentions `(KGen.delGraph ...).edgeFinset.card` in its signature, `Dense7_Core` would require `section ClassicalBridge; open scoped Classical ... end ClassicalBridge` (which `PLAN_K4D13.md` line 169 restricted only to `Wall1_D13.lean`).
- **Exact Fix (Option A strongly recommended):**
  - **Option A (Zero `Classical` in `Dense7_Core`, no extra import):** Keep `K4D13.Dense7_Core`'s imports unchanged, add a local `private lemma card_cross_eq_sum_extNbrs` (~30 LOC, shared by `dense7_structure_or_bound` and `t3_u4_e18_eq70_absurd`), and state `t3_u4_e18_eq70_absurd` with pure-decidable hypothesis `hCout : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ 18`. Prove `|C| + |E(G[U])| + ∑ slackE ≤ 4 * 13 + |C_out| ≤ 70` in 10 lines directly from public `KGLow.No3T_Compl.{card_extNbrs_add_scoreF_eq, two_mul_inducedEdges_eq_sum_degInU}` (which immediately forces `|E(G[U])| = 0`, `degInU = 0`, `slackE = 0`, and `|extNbrs C U u| = 13` for all `u ∈ U`!). In `Wall1_D13.lean`'s `ClassicalBridge`, bridge `(C.filter ...).card ≤ (delGraph ...).edgeFinset.card` (exact same 12 lines as `KGLow/No3T_Accounting.lean:118–136`) before calling `t3_u4_e18_eq70_absurd`.
  - **Option B:** Replace `public import KGLow.No3T_Compl` with `public import KGLow.No3T_Accounting` in `K4D13.Dense7_Core` (`+0.0 MiB` Mathlib disk), write local `private lemma card_cross_eq_sum_extNbrs`, and wrap `t3_u4_e18_eq70_absurd` inside `section ClassicalBridge; open scoped Classical ... end ClassicalBridge`.

### `MAJOR-2`: `K4D13.Wall2_D13` Monolithic LOC & `VmRSS` Cap Risk — Pre-Split Before Build

- **Locations:** [PLAN_K4D13.md §4.1–§4.2 #7 (lines 234–235, 256), §5.2 #7 (lines 306–308), §7 R1 (line 371)](file:///workspace/research/STRC6/k4d13/PLAN_K4D13.md#L234-L308).
- **Root Cause:** Every Wall 2 dispatcher in `KGLow` (`Staircase_Ham.lean:104–194` [`91` LOC], `Staircase_Case2Lower.lean:16–45,79–134` [`85` LOC], `Staircase_Case2a.lean:23–66` [`44` LOC], `Staircase_Case2b.lean:19–65` [`47` LOC], `Staircase_Case2.lean:18–60` [`43` LOC], `Staircase_Refute.lean:16–119` [`104` LOC] — **`414` LOC total**) hardcodes `4 * k - 2 ≤ Δ` or `threshR1 k ≤ Δ` and therefore **cannot** be called by `K4D13.Wall2_D13` at `Δ = 13`. Moreover, `KGLow` specifically split those `414` LOC across `6` modules under `E8` to keep `PassMax ≤ 1,000 MiB` ([VERIFY_KGL.md line 234](file:///workspace/research/STRC6/kglow/VERIFY_KGL.md#L234)). Re-implementing all of them across `3` modes (`δ = 0`, `Δ = 13 ∧ δ = 1`, `14 ≤ Δ ∧ δ = Δ - 13`) inside a single planned `K4D13.Wall2_D13` (`est. ~255 LOC`) will realistically land at **`~340–400` LOC**, risking both the hard `≤ 395`-LOC cap and the `≤ 1,000 MiB` `VmRSS` cap.
- **Exact Fix:** Promote Risk R1's 2-way split into the **baseline plan** (`11` `K4D13` modules total):
  - **`#7a K4D13.Wall2_Case2_D13`** (`~165–185` LOC; imports `K4D13.Arith_D13`, `K4D13.Staircase_Realize_Low`, `KGLow.Staircase_Ham`, `KGLow.Staircase_Case2Lower`): `staircase_compl_contradiction_d13`, `case2_mstar_le_d13` (`13 ≤ Δ`), `case2_lowerZ_bound_d13`, `case2a_refute_d13`, `case2b_refute_d13`, `smallT_case_b_pos_d13`.
  - **`#7b K4D13.Wall2_D13`** (`~165–185` LOC; imports `K4D13.Wall2_Case2_D13`): `strict_deficit_refute_d13`, `smallT_case_b0_d0_d13`, `smallT_case_b0_d_pos_d13`, `smallT_core_d13`, `smallT_refute_d13`, `smallT_extremal_structure_d13`.
  Both modules stay well below `210` LOC and project safely to `~810–870 MiB ≤ 1,000 MiB`.

### `MINOR-1`: Incomplete Port-Diff Tag List for `K4D13.Staircase_Realize_Low`

- **Location:** [PLAN_K4D13.md §3.2 (line 208), §5.2 #3 (line 291), §6.2 Gate V4 (line 354)](file:///workspace/research/STRC6/k4d13/PLAN_K4D13.md#L208).
- **Issue:** In addition to `D-MOD` (adding `public import KGLow.Staircase_Realize`), `D-NS` (`namespace K4D13` / `end K4D13`), and `D-THRESH` (line 48 `(hΔ : 4 * k - 2 ≤ Δ) → (hΔ : 2 * k ≤ Δ)`), adapting [KGLow/Staircase_Realize.lean](file:///workspace/research/STRC6/kglow/src/KGLow/Staircase_Realize.lean) cleanly requires three mechanical edits not listed in line 208:
  1. Line 15: `open SimpleGraph KGen` → `open SimpleGraph KGen KGLow` (so `IsStaircaseValid`, `scoreF`, `edgeWeight`, `sortRel*`, `card_extNbrs_add_scoreF_eq`, `common_neighbors_ge_of_nonadj_sharp`, `c2k_of_simpleCycle_2k_list` resolve unqualified inside `namespace K4D13`; verified zero name collisions);
  2. Lines 19–21: delete `def IsStaircaseValid` (reused from `KGLow.Staircase_Realize`);
  3. Line 46: rename `theorem c2k_of_staircase_simpleCycle_2k` → `c2k_of_staircase_simpleCycle_2k_low` (`D-NAME`).
- **Exact Fix:** Record all tags (`D-MOD`, `D-NS`, `D-DEDUP`, `D-NAME`, `D-THRESH`) explicitly in `STRC6/k4d13/PORT_DIFF_LOG.md` and `tools/check_port_diff.py` so `lines 23–42` and `lines 55–188` are verified byte-identical!

### `MINOR-2`: `KGLow.Staircase_Arith.int_sq_nonneg` Is `private`

- **Location:** [PLAN_K4D13.md line 304](file:///workspace/research/STRC6/k4d13/PLAN_K4D13.md#L304); [KGLow/Staircase_Arith.lean:16](file:///workspace/research/STRC6/kglow/src/KGLow/Staircase_Arith.lean#L16).
- **Issue:** `int_sq_nonneg` is `private` in `KGLow.Staircase_Arith`, so `K4D13.Arith_D13` cannot import it.
- **Exact Fix:** Include a local 5-line `private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x` in `K4D13/Arith_D13.lean`.

### `MINOR-3`: `K4D13.Wall1_D13` Realistic LOC (`~310–355` vs. Planned `~245`)

- **Location:** [PLAN_K4D13.md Table 4.2 #5 (line 254), §5.2 #5 (lines 298–301), §7 R2 (line 372)](file:///workspace/research/STRC6/k4d13/PLAN_K4D13.md#L254).
- **Issue:** Anchoring to `KGLow/K4_KST_N15.lean:168–262` (`95` LOC for `card_delGraph_edges_le_hK4` + `largeT_k4_arith` + `largeT_k4_bound_slack`), adding `h_D13` + `h_D13_superadd` + `c8free_edges_le_hD13` (`~50` LOC) + `exists_dense7_comp_of_t3_ge_19` (`~95–120` LOC) + `wall1_T_eq_3_dispatch` for both bound and stability (`~65–85` LOC) puts `Wall1_D13` at **`~310–355` LOC** (still `< 395`, but closer than `~245`).
- **Exact Fix:** Keep Risk R2's 2-way split (`K4D13.Wall1_H13` + `K4D13.Wall1_T3`) pre-ready if `Wall1_D13` exceeds `350` LOC or `950 MiB`.

### `MINOR-4`: Tooling Copy List, Hardcoded `DEFAULT_PROGRESS_MD`, and Upstream `.olean` Parity Path Normalization

- **Location:** [PLAN_K4D13.md §6.1 (lines 320–326)](file:///workspace/research/STRC6/k4d13/PLAN_K4D13.md#L320-L326); [kglow/tools/lean_build.py:15,38](file:///workspace/research/STRC6/kglow/tools/lean_build.py#L15); [kglow/OLEAN_HASHES_build.sha256](file:///workspace/research/STRC6/kglow/OLEAN_HASHES_build.sha256).
- **Issues & Exact Fixes:**
  1. Line 320 omits `compile_kglow.py` (to adapt to `compile_k4d13.py`) and `run_audit.py` (invoked by `replay.sh`); copy and adapt all five tool scripts into `STRC6/k4d13/tools/`.
  2. `kglow/tools/lean_build.py:15` hardcodes `DEFAULT_PROGRESS_MD = "/workspace/research/STRC6/kglow/BUILD_PROGRESS.md"` (and line 38 writes `# KGLow Lean Build Progress`); immediately rewrite line 15 to `"/workspace/research/STRC6/k4d13/BUILD_PROGRESS.md"` (and line 38 to `# K4D13 Lean Build Progress`) when copying, so zero writes can ever touch frozen `STRC6/kglow/`.
  3. `STRC6/kglow/OLEAN_HASHES_build.sha256` stores `61` entries prefixed `kgen_olean/KGen/...olean` (`21`) and `olean/KGLow/...olean` (`40`, including the `2` unused modules `Stability_Parametric`, `StabilityUnique`), whereas `K4D13` writes into `/tmp/K4D13/kglow_olean/KGLow/...olean` (`38` modules). The parity script must match by normalized module path (`KGen/...` and `KGLow/...`) over the exact `21`-module `KGen` and `38`-module `KGLow` subsets rather than running raw `sha256sum -c`.

### `MINOR-5`: Minor Table 2.1 Module Counts & Table 3.1 Defining Submodule Citations

- **Locations:** [PLAN_K4D13.md Table 2.1 (line 162), Table 3.1 (lines 195–197)](file:///workspace/research/STRC6/k4d13/PLAN_K4D13.md#L162-L197).
- **Issues & Exact Fixes:**
  1. Table 2.1 line 162 reports `2,728–2,765` transitive modules for Tier C2 (excluding `K4D13.*` modules); total transitive modules including `K4D13.*` is `2,729–2,774` (identical `787.91 MiB` Mathlib disk closure).
  2. In Table 3.1, note exact defining submodules for traceability (all transitively re-exported cleanly): `KGen.{delGraph, compHalfSum, card_edgeFinset_delGraph_eq_sum_components}` are in `KGen.TutteBergeEasy` (`:22,27,217`); `KGLow.{WoodallThm4Prop, hCPW}` are in `KGLow.CliquePaddedWoodall_Core` (`:19,24`); `KGLow.{IsSimplePathList, card_filter_mem_edgeFinset_eq_degree}` are in `KGLow.K4_PathSplit` (`:21,29`).

---

## Part 4. Final Verdict

- **Findings Count:** **`1 BLOCKING`**, **`2 MAJOR`**, **`5 MINOR`**.
- **Mathematical Soundness:** **100% SOUND** (all `36` $(|U|, T)$ cells at $\Delta \ge 13$, both conceptual `HamAvg` small-graph theorems, $T = 3$ dense-core dichotomy & $K_{4,7}$ refutation, 3-mode Wall 2 arithmetic, $\Delta \ge 14$ stability, $\Delta = 13$ equality stability, and $\Delta \ge 13$ exact extremal uniqueness verified independently with zero gaps and zero counterexamples; the single `BLOCKING-1` item is purely the `2 * k - 1 ≤ Δ` vs. `2 * k ≤ Δ` `ℕ`-subtraction underflow on the weakened threshold of `Staircase_Realize_Low`, well below `Δ = 13`).
- **Required Pre-Build Errata Before Hydrogen Starts:**
  1. Apply **`BLOCKING-1`** (`(hΔ : 2 * k ≤ Δ)` in `K4D13.Staircase_Realize_Low`, plus `MINOR-1` port-diff tags `open SimpleGraph KGen KGLow`, delete `def IsStaircaseValid`, rename theorem).
  2. Apply **`MAJOR-1`** (Option A recommended: pure-decidable `C_out` hypothesis + local `card_cross_eq_sum_extNbrs` in `K4D13.Dense7_Core`, or Option B: `public import KGLow.No3T_Accounting` + `ClassicalBridge`).
  3. Apply **`MAJOR-2`** (pre-split `#7` into `K4D13.Wall2_Case2_D13` + `K4D13.Wall2_D13` for `11` total `K4D13` modules).
  4. Apply **`MINOR-2`–`MINOR-5`** (local `int_sq_nonneg` in `Arith_D13`; keep `Wall1_D13` R2 split ready; adapt `compile_k4d13.py`/`run_audit.py`, rewrite `DEFAULT_PROGRESS_MD` in `lean_build.py`, and normalize `38/38` `KGLow` parity paths).

**Verdict: `READY-AFTER-FIXES`**


---

## Neon peer review of PR #237 (audit/NEON_REVIEW_237.md, Gemini 4 Neon xhigh, fresh session, 2026-12-03 02:26 PST): errata and status
Verdict ACCEPT-AFTER-FIXES: 0 BLOCKING, 1 MAJOR, 4 MINOR. Statement fidelity EXACT. All 36 cells, the 15 inequalities and
6 identities, both HamAvg small-graph theorems, and no hidden Δ ≥ 14 use: SOUND. Hygiene over all 72 modules CLEAN; axioms
standard; all build attempts ≤ 1,000 MiB. The reviewer read the working directory STRC6/k4d13 rather than this dossier, so some
points are already covered by the dossier's audit/ files. Native follow-up 2026-12-03 (not independent; no Lean source or olean
changed; no Lean run):
- N1 (MAJOR-1) Arith_D13.olean differs between OLEAN_HASHES_build and _replay. -> ALREADY EXPLAINED in audit/VERIFY_NATIVE.md V1.
  The olean stores the one compiler warning (unused `hb1`, Arith_D13.lean:73), with the absolute source path; it is the only K4D13
  olean that contains an absolute path. Re-checked without Lean: substituting the path in
  /tmp/k4d13_pathparity_aaaaaaaaa's olean gives SHA-256 863ebdea… = build. 71/72 others identical. tools/replay.sh now asserts
  this (N2). Renaming hb1 → _hb1 would remove the exception but needs a rebuild; DEFERRED (cosmetic, not soundness).
- N2 (MINOR-1) replay.sh did no checks after building. -> FIXED: tools/replay.sh now asserts 72-module parity against
  audit/OLEAN_HASHES_build.sha256 (Arith_D13 is the only allowed exception), at most one K4D13 compiler warning (the known
  Arith_D13 one), and check_port_diff.py. The logic was dry-run against the 2026-11-30 replay /tmp/k4d13_nv: bad = 0,
  1 warning, port diff PASS. The replay memory telemetry is now committed as audit/REPLAY_PROGRESS.md (74 rows).
  tamper_results*.json were already committed in audit/.
- N3 (MINOR-2) AuditTypes covers only part of the surface (no ULift.{1} (Fin 0) instance); tamper patterns G_wall2_13to12 and
  L_drop_hC8 are not unique (the first mutates the private strict_deficit_refute_d13 — still a valid, rejected tamper); there is
  no sorry-propagation tamper from P7Free_N7. -> DEFERRED: each needs new Lean runs. audit/types.out already shows {V : Type u_1}
  on the headline, uniqueness and Fin forms, and the HamConn7 sorry tamper shows sorryAx propagation into the headline.
- N4 (MINOR-3) documentation drift. -> FIXED: PORT_DIFF_LOG 188 → 186 LOC; PLAN_K4D13_ERRATA note on the final 13-module /
  4-tool layout (run_audit.py not shipped); PROOF Theorem 2 note: the gap is Δ − 14 (0 at Δ = 14). The Lean docstring in
  StabilityUnique_D13 is unchanged, so the oleans stay byte-identical.
- N5 (MINOR-4) P7Free_N7 PassMax 954.5 MiB is above the 950 MiB Gate-0A advisory (the binding cap of 1,000 MiB is met);
  smaps_file_kb counts clean pages only and is display-only. -> NOTED, no change.
