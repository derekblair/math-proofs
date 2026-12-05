Neon critique of a plan, not a proof; native review pending

# CRITIQUE_K4D9 — Independent Adversarial Critique of `PROOF_K4D9.md`

> **Target under review:** `STRC6/k4d9/PROOF_K4D9.md` (SHA-256 `1817aedef9b1b2e21dfd6e04ea5dff518362d1fe7851d1f02a37177a0e414b91`, verified `OK`).
> **Independent verification scripts:** `/tmp/k4d9crit/{crit1_sanity.py, crit1_cegar_deep.py, crit2_cells.py, crit2b_details.py, crit3a_cell43.py, crit3b_big9_25.py, crit3c_34_25_w70.py, crit3d_k25_and_modcount.py}` (all executed under `ulimit -v 1500000 && timeout 600 nice -n 19`, strictly one at a time, pure Python / PySAT / `geng`).

---

## (1) Target sanity: is the search for $|C| \ge 43$ adequate?

**Short answer:** The target $|C| \le 42$ survives our independent adversarial tests (no counterexample with $|C| \ge 43$ was found), **but** the plan's §0 search (`PROOF_K4D9.md:9-46`) had substantial blind spots—most notably assuming $C = E(G)$ ($2K_2$-free) in almost all structured searches and testing zero $T \ge 1$ cells with $C \subsetneq E(G)$.

### Gaps in the plan's §0 search (`PROOF_K4D9.md:9-46`, `/tmp/k4d9/sanity*.py`)
1. **Almost every structured test assumes $C = E(G)$ ($2K_2$-free), ignoring non-$C$ bridge edges ($C \subsetneq E(G)$):**
   - The exhaustive blow-up searches (`sanity_search.py:66-190`, `sanity_part2.py:81-132`), $G_4^{(2)}/G_4^{(3)}$, hairy cliques, bipartite chain graphs, and $C_5$ blow-ups all test only $2K_2$-free graphs ($C = E(G)$).
   - Non-$C$ bridge edges in $E(G) \setminus C$ can join pairs of $C$-edges that would otherwise form an induced $2K_2$ (inside $G[U]$, between $U$ and $W$, inside $W$, or between components of $H - U$).
   - The plan's only $C \subsetneq E(G)$ checks were:
     - `genc8 -D9` on $n \le 13$ (`|E(G)| <= 39`, rigorous for $n \le 13$);
     - Random-start SA/LNS (`sanity_search.py`, `sanity_part2b.py`), which stalled at $|C| \in \{36..38\}$—failing to rediscover even the known $G_4^{(2)} = 40$ or hairy $K_7 = 42$ from random starts (weak evidence, cf. `CRITIQUE_K4D10.md:25-26` E8);
     - Symmetry-broken CEGAR-SAT on `(7, 0)` at $|W| = 9$ (`sanity_sat.py`), which **timed out on 4 of 5 barriers** (`K5+2K1`, `K4+3K1`, `K4+K2+K1`, `K3+K3+K1`) and never tested $|W| \ge 10$ (note hairy $K_7$ has $|W| = 21$, $G_4^{(2)}$ has $n = 27$, $G_4^{(3)}$ has $n = 22$).
2. **Specific structured families missed by the plan:**
   - **Mixed clique + independent-set blow-ups of $n = 6$ connected $2K_2$-free graphs:** `sanity_search.py:128` capped clique-part blow-ups at $n \le 5$ (reaching only 31).
   - **Arbitrary $5..8$-vertex $C_8$-free cores with non-$C$ bridge edges ($C \subsetneq E(H)$) + pendants on a clique $S \subseteq H$** and **generalized $K_a \vee H$ / $K_a + K_b$-attachment hybrids with $C \subsetneq E(G)$**.
   - **Targeted $C \subsetneq E(G)$ (with arbitrary $W$-$W$ and $Q$-$Q$ non-$C$ bridges) CEGAR-SAT on $T \ge 1$ cells**—`(5, 2)`, `(4, 3)`, `(3, 4)`, `(2, 5)`—and on `(7, 0)` at $|W| \in \{10, 12\}$ including forced $g = e(G[U]) - C_{\text{in}} \ge 2$ deficits.

### Independent tests of the missed families (`/tmp/k4d9crit/crit1_sanity.py`, `/tmp/k4d9crit/crit1_cegar_deep.py`)
- **Mixed clique + independent blow-ups of all 72 connected $n = 6$ $2K_2$-free graphs** (1,436 clique-mask configurations, 12.56s): **best $|C| = 36$**.
- **Generalized $K_a \vee H$ + pendants ($a \in \{2..6\}$, $b \in \{2..7\}$, $C \subsetneq E(G)$ allowed):** **best $|C| = 36$**.
- **Exhaustive $5..7$-vertex $C_8$-free cores + max pendants on any clique $S \subseteq H$ ($C \subsetneq E(H)$ allowed):** **best $|C| = 42$** (hairy $K_7$ uniquely: `ncore=7, e=21, |S|=7, max_c=21, pend=21`).
- **All 392 $8$-vertex dense-free cores ($e = 16..19$) + max pendants ($C \subsetneq E(H)$ allowed, 2.11s):** **best $|C| = 39$**.
- **Generalized $K_a$ + balanced $K_b$-attachments + pendants ($a \in \{3..7\}$, $b \in \{1..4\}$, $C \subsetneq E(G)$ allowed):** **best $|C| = 42$** (hairy $K_7$).
- **Targeted CEGAR-SAT (`cadical195`, $C \subsetneq E(G)$ and $W$-$W$ non-$C$ bridges allowed, target $|C| \ge 43$):**
  - `(7, 0)` at $|W| = 10$ ($N = 17$): `(K6-e)+K1` **UNSAT** (0.31s), `K5+2K1` **UNSAT** (3.43s); `K4+3K1` ($W=10$) and `K4+3K1` with $g \ge 2$ ($W=12$, $N=19$) hit the 10s budget (no SAT model).
  - `(5, 2)` $Q = K_5$ ($W = 8$, $N = 18$): `GU = K4+K1` **UNSAT** (4.35s); `GU = 2K2+K1` hit 10s budget.
  - `(4, 3)` ($W = 8$, $N = 19..20$): `K6+pendant` with `GU = K3+K1` **UNSAT** (5.12s) and `GU = K1,3` **UNSAT** (0.79s); `K5+K3` with `GU = I4` hit 10s budget.
  - `(3, 4)` ($W = 7$, $N = 19$): `9v e=21` 3-hub survivor (`GU = I3`, `K3`) **UNSAT** (0.31s, 0.07s); `9v e=19` non-3-hub survivor (`GU = I3`, `K3`) **UNSAT** (0.17s, 0.04s).
  - `(2, 5)` ($W = 8$, $N = 21$): all 8 `11v e=25` graphs matching the 3 survivor degree sequences (both `GU = I2` and `K2`, 16 runs) **UNSAT** in 0.00–0.02s each.

**Section (1) conclusion:** No counterexample with $|C| \ge 43$ surfaced across the missed non-$2K_2$-free or $T \ge 1$ families; the target $|C| \le 42$ appears sound, though the plan's §0 evidence was narrower than claimed (`MINOR-1`).

---

## (2) Cell table at $\Delta = 9$ ($\text{need} = 43$) & audit of carried-over `K4D10` lemmas

### Independent recomputation of the 36-cell table (`/tmp/k4d9crit/crit2_cells.py`)
- **Ladder & cell partition counts confirmed:**
  - $U_c(1..15) = [0,1,3,6,10,15,17,20,23,26,30,33,36,39,42]$ and $U_{c,9}(1..15) = [0,1,3,6,10,15,17,19,22,25,29,32,35,38,41]$ recomputed independently via the Dirac ($\delta \le 3$) + cut-vertex ($6+6$ losing $\ge 1$ edge at $\Delta = 9$) recurrence: exact match.
  - Across all 36 cells $(|U|, T)$ with $|U| + T \le 7$ and all partitions of $T$: **23** cells are naive-OK ($9|U| + h_{\text{true}} \le 42$), **$(0, 7)$** drops from $45$ to $41$ under $U_{c,9}$ (`SCCyc(9..15)` + Ladder), and the exact same **12** cells exceed 42 under $9|U| + h_{\text{lad}}$.
- **Independent PySAT verification of `SCCyc(9..15)`:** Independently encoded strong-clique cycle $C_L$ + CEGAR $C_8$-forbids in `cadical195` (zero code shared with `measure_ext.py`): **all 7 lengths $L = 9..15$ proved UNSAT in 0.19s total**. `SCCyc(9..15)` is mathematically sound.
- **Reproduced plan scripts:** `fast_abs.py`, `measure_ext.py`, `measure_43_52_61.py`, `measure_risks.py`, `exp_hard_vecs.py`, `test_early_r2.py`, `exp_final_check.py`, `exp_gs9_qt` all matched verbatim (`measure_int.py` crashes at line 193 with `KeyError: 2` because its `ATLAS` omits `u=2`, fixed in `measure_43_52_61.py`).

### Audit of carried-over `K4D10` lemmas (checking every $\Delta \ge 10$ / hardcoded-10 hypothesis)
| Carried-over item (`PROOF_K4D9.md:59-65, 268`) | Audit result at $\Delta = 9$ | Evidence |
|---|---|---|
| `K4D10M.K7.k7c` (`K7Count.lean:116`) | **OK verbatim** | Parametric in `Δ` with `h6 : 6 ≤ Δ`. |
| `K4D10M.LQ.lemmaQ` (`LemmaQ.lean:198`), `K4D10M.SL.sl` (`SL.lean:78`) | **OK verbatim** | Genuinely $\Delta$-free. |
| `K4D10Y.Q8.q8_false` (`Q8.lean:163`) / `HamCert` | **OK verbatim** | Genuinely $\Delta$-free ($U(8) \le 19$ under 7-set sparsity $\le 17$). |
| **`K4D10M.{K4P, Classes}` (`k4p'`, `k4psl'`, `k4sl`)** | **WRONG verbatim reuse claim (`MAJOR-1`)** | `PROOF_K4D9.md:61, 268` claims "Read-only verbatim" reuse, but `K4P.lean:82` (`k4p'`) and `Classes.lean:40, 75` (`k4sl`, `k4psl'`) check **2-set** `Ry + Rz > deg(v)` (full degree 9, not `cap[v]`), whereas the plan's scripts (`measure_int.py:98-103`, `measure_43_52_61.py:66-69`) check **3-set** `Rx + Ry + Rz > cap[v]`. Reusing `K4D10M` verbatim leaves **+39 raw / +20 orbits** in `(7,0)` (`344/134` vs `305/114`), **+11 raw / +7 orbits** in `(6,1)` (`37/23` vs `26/16`), and **+18 raw / +10 orbits** in `(5,2) e=4..7` (`82/33` vs `64/23`). The 3-set `cap[v]` version IS mathematically sound (since $R_t \subseteq N_{\text{out}}(v)$ of size $\le \operatorname{cap}[v]$) but needs ~40 lines of new Lean. |
| `K4D10M.Class15.class5` (`Class15.lean:54-55`) | **Broken at $\Delta=9$** (plan notes 0/305) | Hardcodes `10 ≤ X0.card`, `N0.card ≤ 10`. |
| `K4D10{G,F,V,W,X,Y,Z}` core defs | **Hardcode `Δ = 10` / target `49`** | `World.Hyp`, `Check.capU`, `Check.adm`, `Frame.k7c_dense`, `Bridge` (`92`, `hdeg ≤ 10`) all require $\Delta = 9$ copies; plan understates required redesign in `Q6`, `Check.adm`, `Cell43.Comp`, and `Big34_9`. |

### Cell-by-cell flaws, gaps, and errors at $\Delta = 9$
1. **Cell `(7, 0)` — `BLOCKING-1`: downward-closure soundness bug + unsolved algorithm (`PROOF_K4D9.md:168-169, 223, 234`):**
   - **Soundness bug:** Reducing `(7, 0)` to the 305 raw / 114 `Aut(F)`-orbit minimal vectors at $\sum m_x = 43 - e(G[U])$ relies on downward closure ($n \ge m$), which is **only valid when the closing argument never uses $C_{\text{in}}$** (cf. `CRITIQUE_K4D10.md:75, 87` E22). If $g = e(G[U]) - C_{\text{in}} > 0$ edges of $G[U]$ are non-$C$ edges, $C[K]$ loses up to $g$ edges and $\tau(C[K])$ drops.
   - **Exact enumeration over all $g \ge 0$ (`crit2b_details.py`):** Post-`(w70d + ext7 + K4P_3set)` survivors are:
     - $g = 0$: **305 raw / 114 orbits** (50 $F$-cls);
     - $g = 1$: **50 raw / 23 orbits** (14 $F$-cls);
     - $g = 2$: **5 raw / 4 orbits** (4 $F$-cls) — including concrete counterexample $G[U] = K_4 + 3K_1$ (`F_id = 1184`), $m = (3,3,3,9,9,9,3)$, $C_{\text{in}} = 4$, where `w70d`, `ext7`, `K4P/K4P′` all fail AND dropping 2 edges from $K_4$ drops $\tau(C[K_4])$ from 3 to 2 so $9 \times 2 = 18 \le 24 = \sum_{K_4} \operatorname{cap}_v$;
     - $g \ge 3$: **0** survivors.
     Thus any $C_{\text{in}}$-dependent checker must close **141 orbits** (`114 + 23 + 4`) against worst-case $g$-edge deletions from $C[U]$, not 114 orbits at $g = 0$.
   - **Plan's sketched closure fails on 109 / 141 orbits (83 / 114 even at $g = 0$):** Testing single-$u$ `C_in`-cover demand ($m[u_0] \cdot \tau_{\min}(C[K]) > \sum_K \operatorname{cap}_v$) + 5-vertex path in $K$ ($m[u_0] \ge 2, \tau_{\min} \ge 2$, all-pairs $P_5$ in $G[K]$) closes only **31 / 114 orbits at $g = 0$** (24 demand, 8 $P_5$ — note the plan's own example `F_id = 314`, `(K_6-e)+K_1`, fails demand $3 \times 4 = 12 \le 26$ and only closes by $P_5$), only **1 / 23 at $g = 1$**, and **0 / 4 at $g = 2$**.
2. **Cell `(4, 3)` — `BLOCKING-2`: `gen43` R1–R5 fails completeness (`OPEN = 1` on $Q = K_{2, 5}$) + `MAJOR-2` `Q6`/`Comp` blowup (`PROOF_K4D9.md:148-152, 220`):**
   - **Completeness failure:** Our exact full 4,888-orbit sweep (`crit3a_cell43.py`, calibrated `0/17` diffs against `test_early_r2.py`) returned **`CLOSED = 4,887, OPEN = 1`**, with `OPEN` at `e = 10`, $Q = K_{2, 5}$ (`cq = [(0,2)..(0,6),(1,2)..(1,6)]`), $F = K_3 + K_1$ (`F_id = 12`), $m = (6, 8, 8, 8)$ — confirmed by the plan's **own unmodified** `/tmp/k4d9/test_early_r2.py:gen43_compare` returning `('OPEN', 8, 1)` on both `early_r2=False` and `early_r2=True`.
   - **Root cause & exact fix:** At `lam = [0,0,0,0,0,0,0]`, `K4D10G.Check.wcheck` (`Check.lean:160, 163`) checks only aggregate `free = 43` across $Q$ (`8 * 2 = 16 <= 43`), missing that hubs `0, 1` have only `free_0 = free_1 = 4 < 8`, forcing $\ge 4$ vertices of $W(1)$ to use the 5-leaf cover `{2..6}` (which self-conflicts via `r3_conf[1][1]` through `2-0-4-1-3`). Adding a 5-line per-vertex free-degree check `R5′` closes $K_{2, 5}$ (`CLOSED`, 5,732 leaves, `crit3d_k25_and_modcount.py`), or a 15-line hand lemma for $Q = K_{2, 5}$ closes it in 0 `gen43` modules.
   - **`Q6.go6` blowup (`PROOF_K4D9.md:152`):** `K4D10G.Q6.go6` (`Q6.lean:76`, `gen_cell6.py:88-92`) enumerates all $\binom{15}{E}$ unsorted 6v masks: `121` at $\Delta = 10$ explodes **40.9×** to **`4,944`** (`3,003` at $E = 10$, causing >9M list comparisons in one `decide +kernel` + 3,003-arm `rcases` OOM). Sorting the 6 vertices by non-increasing degree (`d0 >= ... >= d5`) cuts `4,944` $\to$ **`153`** masks (**32.3×** reduction). Also `Cell43.Comp` must handle all **12** `{5, 3}` shapes and **2** `{5, 2}` shapes (which lie inside `|W| = 7`).
3. **Cells `(2, 5)` & `(1, 6)` — `BLOCKING-3`: invalid `21.5k` list-completeness citation + `MINOR-2` survivor misclassification (`PROOF_K4D9.md:116-117, 126-127, 182-183`):**
   - **Invalid `21.5k leaves` citation (`PROOF_K4D9.md:183`):** The plan cites `9v e>=19 (395 graphs, 21.5k leaves)` as the base for `(2, 5)`/`(1, 6)` list-completeness. That `21.5k` comes from `exp_gs9_qt.c` (`Big34_9`, `D=9, e>=19, 6a+2e<=78`), which **prunes 384/395 graphs via `(3, 4)`'s `QH` condition** and outputs only **11** survivors! `(3, 4)`'s `QH` cannot be used to prove $U_{\text{sc}}(11) \le 26$ (no $|U|=2$ `QH` context) and does not imply `(2, 5)`'s `QH` on 11v supergraphs ($A(Q_{11}) \le A(Q_9) + 2$, failing at $e_{11} \ge 26, A(Q_9) = 6$). Measured honestly **without `QH`** (`crit3b_big9_25.py`), the real `9v e >= 19` list-all tree is **`39,080` leaves / `747` `gen9lean` modules** (`2,589` labelled survivors).
   - **Wrong classification of the 3rd `(2, 5)` 11v $e=25$ survivor (`PROOF_K4D9.md:126`):** `crit2b_details.py` pinpointed the 3 survivors in `d7_n11_e25.g6`: `idx = 0` (`[9,9,8,3^8]`, $\tau = 3$), `idx = 1` (`[9,9,9,3^7,2]`, $\tau = 3$), and `idx = 9` (`[9,9,9,4,3^6,1]`, `blocks = [10,2]`, **$\tau = 4$**, pendant edge misses all 3 hubs). `idx = 9` is NOT a 3-hub `Hub′` graph. *2-line fix:* in `idx = 9` (and `idx = 1`), the 3 degree-9 hubs form a $K_3$ with **0 spare degree** in $G$, so no $C$-edge $xw$ ($x \in U, w \in W$) can join a hub-hub $C$-edge; hence $N^C_{\text{out}}(x) \subseteq Q \implies n_x \le a_{\max} = 4 \implies |C| \le 1 + 8 + 25 = 34 < 43$.
   - **`(1, 6)` `8+6` & `7+6` cut-splits (`PROOF_K4D9.md:116-117`):** `exp_hard_vecs.py:491` checked `8+6` using `d7_n8_e19.g6` (2 `geng` graphs), whereas abstract `7v e>=15 vs K5` leaves 3 dense-free failures (`K_6+pendant`, two `(K_6-e)+pendant`). *Fix:* apply `SC-cut` to the **2-core**, killing **81/81** abstractly (no 8v $e=19$ classification needed). We also verified the plan's unchecked `7+6` (12v $e \ge 31$, $\deg(s) \le 9$) cut-split: **704/704** glued pairs and **9/9** abstract `6v e>=12 vs K5(-e)` close by `SC-cut`.
4. **Cell `(5, 2)` Lemma-Q regime — `MAJOR-4`: incomplete Q3′ sketch, redundant Q3/Q3′ (`PROOF_K4D9.md:158-160`):**
   - Lemma Q3′ (`PROOF_K4D9.md:160`) ignores the case $N_Q(z) = \emptyset$.
   - **Simpler exact fix (eliminates BOTH Q3 and Q3′ and all `LQPath` additions):** `crit2_cells.py` verified **26 / 26** bad vectors (`e=9: 1`, `e=10: 25`) contain an $F$-edge $xz$ with $m[x], m[z] \ge 8$. By `K4D10M.SL.sl_or`, $|N_{\text{out}}(x) \cap N_{\text{out}}(z)| \ge 6 > 5 = |Q| \implies \exists a \in W \cap N(x) \cap N(z)$; applying **`K4D10M.LQ.lemmaQ` verbatim** to $x{-}a{-}z$ with $W' = W \setminus \{a\}$, $C'_x = X_x \setminus \{a\}$ ($\ge 7 \ge 3$), $C'_z = X_z \setminus \{a\}$ ($\ge 7 \ge 3$) closes **26/26** in one 5-line lemma.
5. **Cell `(4, 2)` — `MINOR-3`: swapped $F$/$G[U]$ labels & unnecessary `gen43` (`PROOF_K4D9.md:145-146`):**
   - Line 145 swaps $F$ and $G[U]$ (`F_id = 12` has $F = K_3+K_1, G[U] = K_{1,3}, m=(6,8,8,8)$; `F_id = 13` has $F = K_{1,3}, G[U] = K_3+K_1, m=(7,7,7,9)$).
   - **All 7 / 7** `w_bad` vectors at `e = 10` ($Q = K_5$) have a 2-path in $G[U]$ with endpoints $\ge 6 \ge 3$, so **`K4D10M.LQ.lemmaQ` closes `(4, 2)` in 1 line** (0 `gen43` modules, saving 20–50 modules).
6. **Cell `(3, 4)` — `MAJOR-5` / `MINOR-4`: 60 disconnected `Big34_9` survivors & omitted `e=22` count (`PROOF_K4D9.md:135, 142`):**
   - Line 135 omits `u = 3, e_out = 22` (`wud_bad = 74`).
   - Exact anatomy of the 535 labelled survivors of `Big34_9` (`D=9, e>=16`, `crit3b_big9_25.py`): `0` are 7-set dense, **`60` are disconnected** (requiring an explicit connectivity filter/leaf in `Big34_9`'s `Chk`/`Bridge`), and `475` are connected dense-free mapping to the exact `216` iso classes.

---

## (3) Feasibility numbers: independent measurements & realistic scaling estimate

### What we measured exhaustively (not extrapolated)
1. **Cell `(4, 3)` full 4,888-orbit sweep (`crit3a_cell43.py`, `crit3d_k25_and_modcount.py`, 10.6s Python, calibrated 0/17 diffs vs `test_early_r2.py`):**
   - All 4,888 orbits (`286` open Q's): `CLOSED = 4,887`, **`OPEN = 1`** ($K_{2, 5}$), `LIMIT = 0`; `883,092` nodes; `697,622` exact `K4D10G.Cert` leaves (`early_r2 = 557,299`, `leaf_r2 = 128,378`, **`full = 11,945`**, `early_cap = 0`; max single vector `10,142` leaves).
   - Excluding the 3 `SC-cut`-killed `{5, 3}` graphs (`K_5+K_3`, etc.): `283` open Q's, `1,367` jobs, `4,809` orbit vectors, `614` unique `(F, m)`, **`677,860` leaves** (`11,332` `.full`, **~45×** `K4D10G`'s ~260 `.full` leaves!).
   - **The plan's `~7,500–10,000` `V`-module estimate (`PROOF_K4D9.md:188`) is unrealistic by 1.5–1.8×** because it ignores per-vector/per-$Q$/per-job boilerplate (`emit.py:27-69`):
     - `K4D10G` verbatim per-vector (`Arch A`): **59,062 `V`-modules** (`~25` leaves/mod, matching `K4D10G`'s `3,944` mods for `99k` leaves).
     - Shared `PtR` (`1,958`) + shared `Up` (`614`) + 1 `Ctx`/vec (`4,809`) + packed `Part` at $\le 80$ leaves/mod (`9,155` idealized; ~10k–11k with tree-cut waste) + 1 `Main`/job (`1,367`) (`Arch B`): **17,903 `V`-modules**.
     - Packing 3 `Ctx`/module (`Arch C`, unmeasured vs 1000 MiB — single unsplit `Ctx` hit 860 MiB in `LEAN_PLAN_K4D10.md:298`): **14,697 `V`-modules**.
     - Even optimistic `Arch D` (packing `Ctx` directly inside `Part` modules, unmeasured): **13,094 `V`-modules**.
   - Plus `QT` (`484,178` nodes = `2.67×` `K4D10`'s 820 mods $\to$ **`~2,200`** mods) + `Cell/Jobs/QH` + degree-sorted `Q6` (`QTree` 7v survivors jump **14.7×** `125 -> 1,839`, with `936` at `E=10`, whereas a `297`-arm `Cell.E13D` dispatcher already hit **1,239 MiB OVER CAP** in `overcap.log:8`, forcing two-level dispatchers $\to$ **`~2,500–3,500`** mods) $\implies$ **`(4, 3)` total = `~19,500–23,500` modules** (plan: `12,000–15,000`).
2. **Cell `(3, 4)` complete survivor sweep & exact `Big34_8`/`Big34_9` module counts (`crit3b_big9_25.py`, `crit3c_34_25_w70.py`):**
   - **Calibration on `K4D10` (`D=10, e>=20`, colex):** `34,448 + 50 = 34,498` nodes, `17,259 + 50 = 17,309` leaves, `3,966` qh, `345 + 50 = 395` `gen9lean.py (L=400, WQ=4, <=100 leaves)` modules — **exact integer match to `K4D10Z`!**
   - **`Big34_9` (`D=9, e>=16`):** `120,464` nodes (lex) / `122,802` (colex), `60,267` / `61,436` leaves (`14,629` / `18,458` qh), **`1,189` / `1,164` `gen9lean` modules** (`+50` if trivial roots kept) — **actually better** than plan's `1,500–2,000`!
   - **`Big34_8` (`8v, e>=16`, unmeasured by plan):** `11,072` nodes, **`5,561` leaves**, **`129` `gen9lean` modules** (3–4× smaller than plan's `15k–25k` guess!).
   - **Complete `genU(3)` + `early-R2` sweep on ALL 272 survivor Q's (`559` orbit vecs, 1.2s):**
     - `9v`: 216 Q's, **465/465 CLOSED**, `50,065` leaves (`1,159` `.full`);
     - `8v`: 18 Q's, **26/26 CLOSED**, `1,706` leaves (`26` `.full`);
     - `[3, 1]`: 34 Q's, **63/63 CLOSED**, `17,588` leaves (**`2,830` `.full` on `q = 10`!**);
     - `[2, 2]`: 4 Q's, **5/5 CLOSED**, `1,581` leaves (`5` `.full`).
   - **Hidden memory bomb (`MAJOR-3`):** `K4D10G.Check.adm` (`Check.lean:145-148`) scans `List.range (2 ^ c.q)` inside `decide +kernel`, AND `wcheck` (`Check.lean:162, 168`) recomputes `A u` inside the nested `u, v` loop! At $q = 10$ (`[3, 1]`'s 2,830 `.full` leaves) that is `List.range 1024` (8× $q=7$), and at $q = 9$ (`9v`'s 1,159 `.full` leaves) `List.range 512` (4× $q=7$), which will breach 1000 MiB unless `adm` is replaced by minimal-cover DFS / witness-list leaves. Also 272 distinct Q's need shared `PtR` (`~2,400` rows if 1/mod, ~800–1,200 packed) + `Ctx`/`Part`/`Main` $\implies$ `(3, 4)` total **`~3,100–4,200` modules**.
3. **Cells `(2, 5)` + `(1, 6)` sound list-free pipeline (`crit3b_big9_25.py`, `crit3c_34_25_w70.py`):**
   - `9v e >= 19` list-all tree **WITHOUT invalid `(3, 4)` `QH`**: **`39,080` leaves / `747` `gen9lean` modules** (`2,589` labelled survivors $\to$ ~395 iso classes, ~150–250 dispatch mods).
   - `9v -> 10v (e >= 22)` degree-$\le 3$ attachments: **`35,799`** concrete checks (~450–800 mods).
   - `10v -> 11v (e >= 25)` degree-$\le 3$ attachments: **`44,725`** concrete checks (~550–1,000 mods).
   - Plus 10v/11v cut-splits + `(1, 6)` `SC-cut` bridge (~150–300 mods) $\implies$ **`~120k–155k` leaves, `~2,050–3,100` modules**.
4. **Cells `(6, 0)/(6, 1)` & `(7, 0)` box/memory reality check (`crit3c_34_25_w70.py`):**
   - `(6, 0)` boundary box grows `1.74×` (`24k -> 42k`); `(6, 1)` grows `1.57×` (`225k -> 353k`). In `K4D10X`, `T94` already sits at **`999 MiB`** (`LEAN_PLAN_K4D10.md:432`, 1 MiB under cap!) and 8 trees had to be hand-split (`overcap.log:10-21`).
   - `(7, 0)` boundary box is `10.61M` (`0.92×` `K4D10W`, where `P2_00` hit `1,740 MiB` before splitting), PLUS **141 surviving `(F, m, g)` orbits** of which **109/141 have no working algorithm yet** — so `(7, 0)`'s module count is genuinely **unbounded/unknown** (`~1,000–3,500+` only if a compact checker closes all 141 orbits).

### Independent bottom-up estimate vs. `PROOF_K4D9.md:179-194, 279`
| Cell | Plan est. modules | Our measured / bottom-up est. | Key discrepancy / condition |
|---|---:|---:|---|
| `(0, 7)` | 5–15 | **15–25** | Verified (`SCCyc(9..15)` UNSAT). |
| `(1, 6) + (2, 5)` | 1,100–2,800 | **2,050–3,100** | Uses sound NO-QH `9v` (`747` mods) + `80.5k` attachments, not invalid `21.5k`. |
| `(3, 3)` | 30–80 | **30–60** | Confirmed. |
| `(3, 4)` | 2,700–4,400 | **3,100–4,200** | `Big34_9` (`1,189`) & `Big34_8` (`129`) smaller; needs `adm` DFS fix for $q=9,10$. |
| `(4, 2)` | 20–50 | **5–10** | Closed verbatim by `K4D10M.LQ.lemmaQ` (0 `gen43` mods!). |
| **`(4, 3)`** | **12,000–15,000** | **19,500–23,500** | **+7k–8.5k higher** due to `PtR`/`Up`/`Ctx`/`Main` boilerplate + two-level `Cell/Jobs` (needs `K_{2,5}` fix & deg-sorted `Q6`). |
| `(5, 0), (5, 1)` | 50–100 | **50–100** | Confirmed. |
| `(5, 2)` | 400–800 | **400–800** | Lemma Q simplified (1 verbatim lemma); `e=5..7` confirmed. |
| `(6, 0), (6, 1)` | 400–700 | **500–900** | `1.57×` larger box than `K4D10X` (already at `999 MiB`). |
| **`(7, 0)`** | **1,000–3,000** | **1,000–3,500+** *(unbounded)* | **109 / 141 `(F,m,g)` orbits still have NO working algorithm!** |
| Shared / Frame / Interfaces | 500–800 | **500–800** | Needs new 3-set `cap[v]` `K4P/K4P′` (~40 lines). |
| **TOTAL** | **18,000–27,500** | **~27,000–37,000** *(if `(7,0)` solves)* | **3.7–5.0× `K4D10`** (straddles plan's own `30k` GO / `40k` NO-GO gate!). |
| **Sequential wall time** | **10–16 h** (`~2 s/mod`) | **~16–36 h** (`2.2–3.5 s/mod`) | Calibrated on `K4D10`: `7,381` runs = ~4–6 h (`K5+K3` core = 2.2 s/mod, Mathlib = 5–15 s/mod, plus OOM retries). |

**Are the certificate-scaling claims realistic?**
- **Leaves/module $\le 100$:** Achievable for `Big34_9`/`Big34_8`/`Part` subtrees, **but** `modules ~ leaves / 100` (`PROOF_K4D9.md:175`) is **unrealistic** for `(4, 3)` and `(3, 4)` `genU` because `PtR`/`Up`/`Ctx`/`Main` boilerplate and tree-cut waste push effective density to **~35–48 leaves/module** even with aggressive packing (and ~12 leaves/module without it).
- **Memory $\le 1000$ MiB/module:** **Unverified and tight.** Four unmeasured cliffs sit directly on the 1000 MiB boundary: (i) packed multi-`Ctx` modules (`K4D10` single unsplit `Ctx` hit 860 MiB), (ii) `Ctx.adm`'s `List.range (2^q)` on $q = 8, 9, 10$ across `15,352` `.full` leaves, (iii) `Cell/E10` (`936` 7v survivors vs `overcap.log:8`'s `297`-arm `1,239 MiB` OOM) and unsorted `Q6.go6` (`3,003` masks), and (iv) `w6d`/`w70d` trees (`K4D10X.T94` already `999 MiB`).

---

## (4) The first experiment: is it the right one, cheap, and safe?

- **What `PROOF_K4D9.md:218-221` proposed:** Port `gen43` + `early-R2` to C (~2–5 min CPU) and run all 4,888 `(4, 3)` `Aut(F)`-orbit vectors.
- **Cheap and safe?** **Yes — even cheaper than claimed.** We ran the exact 4,888-orbit sweep in **10.6 seconds of pure Python** under `ulimit -v 1500000` (zero C needed), and it **did** expose a genuine completeness failure (`OPEN = 1`, $Q = K_{2, 5}$), which we fixed with 5-line `R5′` (`CLOSED` in 5,732 leaves). We also swept all 559 `(3, 4)` survivor orbits in **1.2 seconds** (`559/559 CLOSED`).
- **Is it the RIGHT first experiment now?** **No.** `(4, 3)` and `(3, 4)` algorithmic completeness are now **already settled** (with concrete fixes), whereas the two true make-or-break unknowns—where the plan currently has **no working algorithm** or **zero measurements**—are `(7, 0)` (109/141 unclosed `(F, m, g)` orbits) and the Lean 1000 MiB memory cliffs.

### Proposed better First Experiment (Gate 0A–0C — cheap, safe, highest kill-value)
Execute in strict order before committing to any bulk code generation or Lean build:
1. **Gate 0A — `(7, 0)` All-`g` Closure Prototype (pure Python, <2 min, <200 MiB RAM):** Build and verify a solver-free closure (either $C_{\text{in}}$-free `W`-type / SL / Hall branching, or $g$-aware `C_in`-cover + `W`-type checker) over **all 141 minimal `(F, m, g)` orbits ($g \in \{0, 1, 2\}$)** against worst-case $g$-edge deletions from $C[U]$, cross-checked on $\ge 5,000$ sampled real graphs. **Pass criterion:** `141/141 CLOSED` with total leaves $\le 200\text{k}$. *(If Gate 0A fails, stop immediately—no other cell matters.)*
2. **Gate 0B — `(2, 5)` + `(1, 6)` Sound `9v -> 10v -> 11v` Extension Verifier (pure Python, <2 min, <200 MiB RAM):** Replay the sound `9v e>=19` NO-QH base (`39,080` leaves $\to$ 2,589 labelled survivors) + `35,799` `9v->10v` + `44,725` `10v->11v` degree-$\le 3$ attachments + 10v/11v cut-splits, verifying 100% close by $C_8$, 7-set dense, `SC-cut`, `QH`, or the 3 `11v e=25` survivors (`idx = 0, 1` `Hub′`, `idx = 9` degree-9 saturation). **Pass criterion:** 100% closed, projected total $\le 3,000$ modules.
3. **Gate 0C — 3-Module Lean Memory Stress Test (3 single `c.sh` runs, <2 min, `CAP = 1000` MiB):** Before emitting thousands of files, compile three synthetic worst-case Lean modules: (i) a packed `(4, 3)` module with 3 `Ctx` + 80 leaves including 10 `.full` leaves on $q=8$, (ii) a `(3, 4)` `[3, 1]` $q=10$ `.full`-heavy module using minimal-cover DFS in `adm`, and (iii) the worst-case $\Delta=9$ `w6d`/`w70d` tree module. **Pass criterion:** all 3 compile at $\le 900$ MiB VmHWM.

---

## Findings

### BLOCKING

- **`BLOCKING-1` — Cell `(7, 0)` downward-closure soundness bug & 109/141 unclosed orbits:**
  - *Evidence:* `PROOF_K4D9.md:168-169, 223, 234` reduces `(7, 0)` to 114 `Aut(F)`-orbits with $\sum m_x = 43 - e(G[U])$ and proposes closing them via `C_in`-cover + demand counting. Downward closure ($n \ge m$) is unsound whenever the closing lemma uses $C_{\text{in}}$ (`CRITIQUE_K4D10.md:75, 87` E22). Running `python3 /tmp/k4d9crit/crit2b_details.py` yields **27 additional surviving orbits** at $g = e(G[U]) - C_{\text{in}} > 0$ (`g=0`: 305 raw / 114 orbs; `g=1`: 50 raw / 23 orbs; `g=2`: 5 raw / 4 orbs, including `F_id = 1184`, $G[U] = K_4+3K_1, m=(3,3,3,9,9,9,3), C_{\text{in}}=4$, where $\tau(C[K_4])$ drops $3 \to 2$ and $9 \times 2 = 18 \le 24$). Moreover, `C_in`-demand + 5-path-in-$K$ closes only **31/114** at $g=0$, **1/23** at $g=1$, and **0/4** at $g=2$ (**109/141 orbits still open**).
  - *Exact fix:* Either (a) replace `C_in`-cover with a $C_{\text{in}}$-free `W`-neighborhood-type / SL / Hall branching checker (preserving downward closure to the 114 $g=0$ orbits), or (b) formalize and close **all 141 minimal `(F, m, g)` orbits ($g \in \{0, 1, 2\}$)** against worst-case $g$-edge deletions from $C[U]$, proving 141/141 closure in Gate 0A before any Lean work.

- **`BLOCKING-2` — Cell `(4, 3)` fails Deciding Gate #1 (`OPEN = 1` on $Q = K_{2, 5}$) under `gen43` R1–R5:**
  - *Evidence:* `PROOF_K4D9.md:220, 307` requires `0` `gen43`-OPEN vectors under R1–R5. Running `python3 /tmp/k4d9crit/crit3a_cell43.py` across all 4,888 orbits gives `CLOSED=4887, OPEN=1`, and `crit3b_big9_25.py` confirms the plan's own unmodified `/tmp/k4d9/test_early_r2.py:gen43_compare` returns `('OPEN', 8, 1)` (both `early_r2=False` and `True`) on `e=10, Q=K_{2,5}, F=K_3+K_1, m=(6,8,8,8)` at `lam = [0,0,0,0,0,0,0]`, because `K4D10G.Check.wcheck` (`Check.lean:160, 163`) only checks aggregate `free = 43` instead of per-vertex `free_0 = free_1 = 4`.
  - *Exact fix:* Either add the 5-line per-vertex free-degree check `R5′` to `wcheck` (verified in `crit3d_k25_and_modcount.py`: closes $K_{2, 5}$ in 5,732 leaves) or discharge $Q = K_{2, 5}$ via a 15-line hand lemma (at most 4 vertices of $W(1)$ can hit hub `0`, forcing $\ge 4$ vertices of $W(1)$ to hit all 5 leaves `{2..6}`, yielding $C_8$ via `1-w1-2-0-4-1_hub-3-w2-1`).

- **`BLOCKING-3` — Cells `(2, 5)` & `(1, 6)` list-completeness cites an invalid `(3, 4)`-`QH`-pruned `21.5k` tree:**
  - *Evidence:* `PROOF_K4D9.md:183` cites `9v e>=19 (395 graphs, 21.5k leaves)`. In `crit3b_big9_25.py`, `21,541` leaves reproduces `exp_gs9_qt.c` (`D=9, e>=19, 6a+2e<=78`), which prunes 384/395 graphs via `(3, 4)`'s `QH` and outputs only **11** survivors. `(3, 4)`'s `QH` is invalid for $U_{\text{sc}}(11) \le 26$ (pure strong-clique bound) and does not imply `(2, 5)`'s `QH` on 11v supergraphs ($A(Q_{11}) \le A(Q_9)+2$, failing at $e_{11} \ge 26, A(Q_9)=6$).
  - *Exact fix:* Replace the invalid `21.5k` tree with the sound **NO-QH `9v e >= 19` list-all tree** (measured in `crit3b_big9_25.py`: **`39,080` leaves / `747` `gen9lean` modules**, `2,589` labelled survivors) followed by concrete degree-$\le 3$ attachment checks (`35,799` `9v->10v` + `44,725` `10v->11v`, verified in `crit3c_34_25_w70.py`) plus 10v/11v cut-splits, verified end-to-end in Gate 0B.

### MAJOR

- **`MAJOR-1` — False verbatim-reuse claim for `K4D10M.{K4P, Classes}` (`PROOF_K4D9.md:61, 268`):**
  - *Evidence:* `K4D10M.K4P.k4p'` (`K4P.lean:82`) and `K4D10M.Classes.{k4sl, k4psl'}` (`Classes.lean:40, 75`) use 2-set `Ry + Rz > deg(v)` (full degree 9), whereas the plan's scripts (`measure_int.py:98-103`) use 3-set `Rx + Ry + Rz > cap[v]`. Running `crit2b_details.py` shows verbatim reuse leaves `+39` raw (`+20` orbits) in `(7,0)`, `+11` raw (`+7` orbits) in `(6,1)`, and `+18` raw (`+10` orbits) in `(5,2) e=4..7`.
  - *Exact fix:* Write a ~40-line `K4D9M.K4PCap` module proving the sound 3-set `N_out(v)` (`cap[v]`) versions of `k4sl` and `k4psl'` (since $X_t \subseteq V \setminus U \implies R_t \subseteq N_{\text{out}}(v)$ of size $\le \operatorname{cap}[v]$) and update `PROOF_K4D9.md:61, 268`.

- **`MAJOR-2` — `(4, 3)` module count underestimated by 7k–8.5k & `Q6.go6` explodes 40.9× (`PROOF_K4D9.md:152, 188, 194, 279`):**
  - *Evidence:* `crit3d_k25_and_modcount.py` measures `4,809` orbit vectors (post-`SC-cut`), `677,860` leaves, requiring **14,697–17,903 `V`-modules** (Arch C–B; `13,094` optimistic Arch D; `59,062` verbatim `K4D10G`) vs. plan's `7,500–10,000`. Meanwhile `K4D10G.Q6.go6` (`Q6.lean:76`, `gen_cell6.py:88-92`) enumerates `4,944` unsorted 6v masks (`3,003` at $E=10$, `crit2_cells.py`), and `QTree` 7v survivors hit `1,839` (`936` at $E=10$ vs `297`-arm `1,239 MiB` OOM in `overcap.log:8`). Total realistic build is **`~27,000–37,000` modules / `16–36 h`**, not `18,000–27,500 / 10–16 h`.
  - *Exact fix:* (a) Add non-increasing degree sorting to `Q6` (cutting `4,944` $\to$ **`153`** masks); (b) split `Cell/E*F*` and `Cell/E*D` into two-level $\le 60$-arm dispatchers; (c) design shared `PtR`/`Up` + packed `Ctx`/`Part` architecture and test memory in Gate 0C; (d) update total budget to `27k–37k` modules / `16–36 h` (or plan a staged conditional theorem per Fallback D).

- **`MAJOR-3` — `K4D10G.Check.adm` `List.range (2^q)` memory cliff on $q = 8, 9, 10$ `.full` leaves:**
  - *Evidence:* `K4D10G/Check.lean:145-148, 162, 168` enumerates `List.range (2 ^ c.q)` and recomputes `c.adm asg u` inside the nested `u, v` loop. At $\Delta = 9$, `(4, 3)` has `11,332` `.full` leaves (`~45×` `K4D10G`, incl. $q=8$), and `(3, 4)` `genU(3)` has **`1,159` `.full` leaves on $q=9$ (`2^9 = 512`)** and **`2,830` `.full` leaves on $q=10$ (`[3, 1]`, `2^10 = 1024`)** (`crit3c_34_25_w70.py`).
  - *Exact fix:* Cache `A u` in `wcheck` and replace `List.range (2^q)` in `Ctx.adm` with minimal-cover branching DFS (or emit explicit minimal-cover witnesses inside `.full` certificate leaves), and stress-test a $q=10$ module in Gate 0C.

- **`MAJOR-4` — `(5, 2)` Lemma Q3′ proof sketch is incomplete (`PROOF_K4D9.md:158-160`):**
  - *Evidence:* `PROOF_K4D9.md:160` sketches `$x{-}y{-}a{-}z$ + lq_p4 or $w_x{-}x{-}y{-}a{-}z$ + lq_p3` without handling $N_Q(z) = \emptyset$.
  - *Exact fix:* Delete BOTH Lemma Q3 and Lemma Q3′. By `crit2_cells.py`, **26/26** residues have an $F$-edge $xz$ with $m[x], m[z] \ge 8$; SL gives $a \in W \cap N(x) \cap N(z)$, and applying `K4D10M.LQ.lemmaQ` **verbatim** to $x{-}a{-}z$ closes all 26 at once.

- **`MAJOR-5` — `Big34_9` yields 60 disconnected labelled survivors & `w6d`/`w70d` trees face thin memory margin:**
  - *Evidence:* `crit3b_big9_25.py` shows 60 of `Big34_9`'s 535 labelled survivors at `D=9, e>=16` are disconnected (not in the 216 connected iso classes); and `crit3c_34_25_w70.py` shows `(6, 1)` boundary box grows `1.57×` over `K4D10X`, where `T94` already sits at `999 MiB` (`LEAN_PLAN_K4D10.md:432`).
  - *Exact fix:* Add a `.disc` (disconnected-component) leaf or bridge filter to `Big34_9` (`K4D9Z.Chk`/`Bridge`) to discard the 60 disconnected survivors directly, and enforce $\le 60$-leaf sub-module splitting on `w6d`/`w70d` (verified in Gate 0C).

### MINOR

- **`MINOR-1` — Narrow §0 target sanity search (`PROOF_K4D9.md:9-46`):** Structured searches assumed $C = E(G)$ and skipped $T \ge 1$ cells with $C \subsetneq E(G)$ and $n=6$ clique blow-ups. *Fix:* Record our `crit1_sanity.py` / `crit1_cegar_deep.py` non-$2K_2$-free & $T \ge 1$ checks in §0.
- **`MINOR-2` — Wrong `Hub′` classification of 3rd `(2, 5)` 11v survivor & `8+6` `geng` cheat (`PROOF_K4D9.md:116, 126`):** `d7_n11_e25.g6` `idx = 9` (`[9,9,9,4,3^6,1]`) has $\tau = 4$ (not 3-hub `Hub′`), and `exp_hard_vecs.py:491` used `d7_n8_e19.g6` instead of abstract `7v e>=15 vs K5`. *Fix:* Close `idx = 9` in 2 lines by degree-9 $K_3$-hub saturation (`|C| <= 34`), and close `(1, 6)` `8+6` abstractly (`81/81`) by applying `SC-cut` to the 2-core.
- **`MINOR-3` — Swapped $F$/$G[U]$ labels & unnecessary `gen43` in `(4, 2)` (`PROOF_K4D9.md:145-146`):** Line 145 swaps $F$ and $G[U]$ on `F_id = 12, 13`, and all 7/7 `w_bad` vectors close directly by `K4D10M.LQ.lemmaQ`. *Fix:* Swap labels and close `(4, 2)` `e = 10` in 1 line via `lemmaQ` (0 `gen43` modules).
- **`MINOR-4` — Minor omissions & script bug (`PROOF_K4D9.md:135`, `/tmp/k4d9/measure_int.py:193`):** `PROOF_K4D9.md:135` omits `u=3, e_out=22` (`wud_bad = 74`); `measure_int.py:193` crashes with `KeyError: 2` (`ATLAS` starts at `u=3`). *Fix:* Add `e=22: 74` to line 135 and note `measure_43_52_61.py` supersedes `measure_int.py`.

---

## Verdict

**Verdict: `GO-WITH-RISKS`**

The target $|C| \le 42$ survives adversarial non-$2K_2$-free and $T \ge 1$ testing, `SCCyc(9..15)` independently verifies UNSAT, and our full sweeps show `(4, 3)` (`677,860` leaves; sole `OPEN` vector $K_{2, 5}$ closed cleanly by 5-line `R5′`) and `(3, 4)` (`559/559` survivors closed, `Big34_9` = `1,189` modules, `Big34_8` = `129` modules) are computationally viable—with `(5, 2)` Lemma Q and `(4, 2)` actually simplifying to verbatim `K4D10M.LQ.lemmaQ` calls—so the overall $\Delta = 9$ direction is worth pursuing rather than abandoning (`NO-GO`). However, the plan **cannot proceed to Lean as written**: it contains three `BLOCKING` errors—most critically an unsound $g=0$ reduction in `(7, 0)` where 109 of 141 surviving `(F, m, g)` orbits still lack any working closing algorithm, alongside the failed `(4, 3)` Gate #1 on $K_{2, 5}$ and an invalid `(3, 4)`-`QH`-pruned `21.5k` citation for `(2, 5)`/`(1, 6)` list-completeness—and it significantly underestimates total scale (**`~27,000–37,000` modules / `16–36 h`** sequential vs. `18,000–27,500 / 10–16 h`, straddling its own `30k` GO threshold) with unmeasured 1000 MiB memory cliffs on packed `Ctx`, $q=9,10$ `List.range (2^q)` `.full` leaves, and `w6d`/`w70d` trees. Proceed **only** to the revised Gate 0A–0C (`(7, 0)` 141-orbit closure, sound `(2, 5)`/`(1, 6)` `9v -> 10v -> 11v` verification, and the 3-module Lean memory stress test), and treat Lean formalization as blocked until all three pass.
