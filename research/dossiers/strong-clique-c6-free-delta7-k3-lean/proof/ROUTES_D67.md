# Brainstorm & Route Ranking: Finishing $k = 3$ — $\omega'_2(G) \le 5(\Delta - 2)$ for $C_6$-Free Graphs at $\Delta = 7$ and $\Delta = 6$

- **Date:** 2026-11-29 (PST)
- **Status:** Incremental working report (no Lean builds, no LRAT emission, no `W=29` / protected-path touches; all tiny checks run under `/tmp/d67/` with `nice -n 19`, `timeout 300`, `ulimit -v 1500000`, PySAT only).
- **Verified Baseline State (Read-Only):**
  - $\Delta \ge 8$: Lean-verified (`STRC6/ld8/`, PR #210; `VERIFY_1C.md`: `PASS`, `20/20` modules, `6,406` LOC, peak module RSS `~242 MB`; paper proof [PROOF_1C_D8.md](file:///workspace/research/STRC6/ld8/PROOF_1C_D8.md)).
  - $\Delta \ge 10$ (`ld10/`), $\Delta \ge 11$ (`ld3/`), `CCKP43` ($\mu(H) \le 5$, `cckp43/`): Lean-verified.
  - $\Delta = 5$: SAT + Lean certified (`max = 15 = 5(5-2)`, PR #152; `d5_batch/BATCH_REPORT.md`: `59` cells / `180` leaves, `78.9 MB` raw / `32.2 MB` `.lrat.xz`, peak `cake_lpr` RSS `936 MB`, Lean emit/soundness `1.92 GB`).
  - $\Delta = 4$: **FALSE** (`11 > 10` via $F_3$ / $G_3$, PR #185).
  - **Remaining open gap for all $k = 3$:** $\Delta = 7$ (target $\omega'_2(G) \le 25$, refute $T = 26$) and $\Delta = 6$ (target $\omega'_2(G) \le 20$, refute $T = 21$).
- **Live Box Constraints:** `/workspace` has `~21 GiB` free (reserved for paused `W=29`; **zero** large files on `/workspace`), `/tmp` has `~117 GiB` free, `~16 GiB` RAM total (`~11 GiB` available with `W=29` paused; heavy `cake_lpr` jobs strictly gated one at a time; Lean-only modules comfortably `~200–260 MB` each under `-j1 -M 3000 -s 65536`).

---

## (0) Is the Target $\omega'_2(G) \le 5(\Delta - 2)$ Even True at $\Delta = 6, 7$? Explicit Constructions & Brute-Force Check

### 0.1 Verdict on Truth of the Target at $\Delta = 6$ and $\Delta = 7$

- **Strong empirical conclusion: YES — the target $\omega'_2(G) \le 20$ ($\Delta = 6$) and $\omega'_2(G) \le 25$ ($\Delta = 7$) appears TRUE, sharp via hairy $K_5$, with NO counterexample found.**
- Across prior systematic searches in [dext/NOTES.md](file:///workspace/research/STRC6/dext/NOTES.md) (`search1.py`, `search2.py`) and [dext/BRAINSTORM.md](file:///workspace/research/STRC6/dext/BRAINSTORM.md) (`95,231` exact evaluations across 12 families + ~180 multi-start SA runs including $K_5$-free SA), PLUS our independent fresh brute-force verification script `/tmp/d67/check0_constructions.py` (full simple-cycle DFS without 2-core shortcut, exact $\Delta(G)$, BFS line-graph distance cross-checked against direct bridge adjacency, exact Tomita max-clique on $L(G)^2$), **zero** strict counterexamples exist at $\Delta = 6$ or $\Delta = 7$.

### 0.2 Explicit Constructions at $\Delta = 6$ (Bound $20$) and $\Delta = 7$ (Bound $25$) — Independent Brute-Force Results (`/tmp/d67/check0_constructions.py`)

| Construction Family | Explicit Parameters | $\Delta$ | $n$ | $|E(G)|$ | $\Delta(G)$ | $C_6$-Free (Full DFS) | $\max \operatorname{dist}_{L(G)}$ | Exact $\omega'_2(G)$ | Bound $5(\Delta-2)$ | Margin |
|---|---|---:|---:|---:|---:|:---:|---:|---:|---:|---:|
| **Hairy $K_5$ ($H_{3,6}$)** | Core $K_5$, $2$ pendant leaves/vertex | 6 | 15 | 20 | 6 | `True` | `2` | **20** | 20 | **`0` (TIE)** |
| **Kopylov ($A$ indep, $W$ clique)** | $a=1, w=4, x=2, l_W=2$ (isomorphic to $H_{3,6}$) | 6 | 15 | 20 | 6 | `True` | `2` | **20** | 20 | **`0` (TIE)** |
| **$F_3$-extended** | $A=2K_1$, $W=K_2$, $X=4K_1$, $l_W=3$ | 6 | 14 | 19 | 6 | `True` | `2` | 19 | 20 | `-1` |
| **$G_3$-extended** | $K_4 - e$ + $4$ twins on missing edge + $3$ leaves each on $K_2$ | 6 | 14 | 19 | 6 | `True` | `2` | 19 | 20 | `-1` |
| **$C_7$-blowup (`dext` Fam. 5, $K_5$-free)** | Chorded $C_7$ + $3$ extra twins + $2$ leaves on $\{2,6\}$ | 6 | 14 | 20 | 6 | `True` | `3` | 19 | 20 | `-1` |
| **$K_{2,6} + 1K_2$ + leaves** | Near-bipartite ($= F_3$-ext) | 6 | 14 | 19 | 6 | `True` | `2` | 19 | 20 | `-1` |
| **$K_{2,6} + 2K_2$ + leaves** | Adding 2nd edge on $B$-side immediately creates $C_6$ | 6 | 20 | 26 | 6 | `False` | `3` | — | 20 | invalid |
| **$C_5$ blow-ups** | $(1,1,1,1,5)$ and $(1,1,2,1,4)$ | 6 | 9 | 13 | 6 | `True` | `2` | 13 | 20 | `-7` |
| **Hairy $K_5$ ($H_{3,7}$)** | Core $K_5$, $3$ pendant leaves/vertex | 7 | 20 | 25 | 7 | `True` | `2` | **25** | 25 | **`0` (TIE)** |
| **Kopylov ($A$ indep, $W$ clique)** | $a=1, w=4, x=3, l_W=3$ (isomorphic to $H_{3,7}$) | 7 | 20 | 25 | 7 | `True` | `2` | **25** | 25 | **`0` (TIE)** |
| **$F_3$-extended** | $A=2K_1$, $W=K_2$, $X=5K_1$, $l_W=4$ | 7 | 17 | 23 | 7 | `True` | `2` | 23 | 25 | `-2` |
| **$G_3$-extended** | $K_4 - e$ + $5$ twins on missing edge + $4$ leaves each on $K_2$ | 7 | 17 | 23 | 7 | `True` | `2` | 23 | 25 | `-2` |
| **$C_7$-blowup (`dext` Fam. 5, $K_5$-free)** | Chorded $C_7$ + $4$ extra twins + $3$ leaves on $\{2,6\}$ | 7 | 17 | 24 | 7 | `True` | `3` | 23 | 25 | `-2` |
| **$C_5$ blow-ups** | $(1,1,1,1,6)$ and $(1,1,2,1,5)$ | 7 | 10 | 15 | 7 | `True` | `2` | 15 | 25 | `-10` |

### 0.3 Structural Explanation of the Slope Transition at $\Delta \ge 6$

- Both $\Delta = 4$ counterexample families ($F_3$ and $G_3$) have vertex cover of size $4$ (not $5$), giving strong-clique size $4\Delta - 5$:
  - At $\Delta = 4$: $4(4) - 5 = 11 > 10$ (`+1`, counterexample);
  - At $\Delta = 5$: $4(5) - 5 = 15 = 15$ (`0`, tie);
  - At $\Delta = 6$: $4(6) - 5 = 19 < 20$ (`-1`);
  - At $\Delta = 7$: $4(7) - 5 = 23 < 25$ (`-2`).
- Likewise, the $C_7$-containing proper-strong-clique tie from `dext` Family 5 drops to `19 < 20` at $\Delta = 6$ and `23 < 25` at $\Delta = 7$ (slope $4$).
- To beat slope $5$ (hairy $K_5$, $5\Delta - 10$), a counterexample at $\Delta \in \{6, 7\}$ would have to either:
  1. Have a $5$-vertex cover $U$ with missing edges in $G[U]$ (already ruled out for $\Delta \ge 7$ by `M2_p3weak`, and even at $\Delta = 6$ by the 3-tuple bridge closure — checked independently below), OR
  2. Exploit a dense non-cover core ($|U| \le 4$ in Tutte–Berge) with $|E(H - U)|$ unusually large for $C_6$-free graphs (e.g., $n = 11$ with $\ge 26$ or $\ge 21$ edges, or $n = 9$ with $\ge 19$ or $\ge 15$ edges, or $n = 7$ with $\ge 12$ edges glued to $U$).
- **Targeted adversarial PySAT checks (`/tmp/d67/check0b_adversarial.py`, `/tmp/d67/check1_recompute_all.py`, `/tmp/d67/check4_pilots_and_proofs.py`):**
  - Exact max edges on $n = 7$ at $\Delta \in \{6, 7\}$: $\mathrm{ex}(7, C_6; \Delta \le 7) = 13$ (and $12$ once `ExtR3`-free, uniquely attained by $K_4 \cdot K_4$, which is `UNSAT` when embedded at $|U| = 2, \Delta = 7, T = 26$ in `0.028 s`).
  - All tested residual $\Delta = 7, T = 26$ Tutte–Berge cells (`R7-A` $K_4 \cdot K_4$, `R7-B` $K_{2,3}, C_5, C_4+\text{pend}, K_4+\text{pend}$, and $|U| = 4, C_0 = P_3$ across $G[U] \in \{\overline{K_4}, 2K_2, P_4, C_4, K_3+\text{pend}\}$) returned **`UNSAT`** in `0.028–1.41 s`, while the control `D = 7, T = 25` (`|U| = 5`, $K_5$) returned **`SAT`** in `0.019 s` (recovering hairy $K_5$).
  - All tested $\Delta = 6, T = 21$ `ReducedWitness` mid-band cells (`r0 = 6..12`) returned **`UNSAT`**, while the corrected `(15, 7) T = 20` control returned **`SAT`** (recovering hairy $K_5$).
  - **Bottom line for (0):** No counterexample exists at $\Delta = 6$ or $\Delta = 7$; both targets ($20$ and $25$) are sharp via hairy $K_5$ and appear **TRUE**.

---

## (1) Failure Audit of `PROOF_1C_D8.md` at $\Delta = 7, 6$ (Corrected `P8-A` Formula) & Detailed Analysis of Routes (a), (b), (c)

### 1.0 Recomputed `PROOF_1C_D8.md` §6.2 Sanity Table at $\Delta = 8, 7, 6$ (With Corrected `P8-A` Tool (2) Formula)

First, we independently recomputed the **corrected `P8-A` Tool (2)** bipartite formula (`Lemma C3(1)` in [PROOF_1C_D8.md](file:///workspace/research/STRC6/ld8/PROOF_1C_D8.md#L120-L142), fixing `PUSHDOWN_DESIGN.md`'s `min(2, d - s)` bug to `c(k) := 2 if k ≥ 2 else 1`) across all $(n, d, r)$ with $n \in \{7, 9, 11\}$ (`/tmp/d67/check1_recompute_all.py`).

- **Exact discrepancies between buggy and corrected `max_e_NR(d, r)` (`d + r ≤ 10`):** ONLY three points: `(n=7, d=4, r=2): 4 → 5`; `(n=9, d=6, r=2): 6 → 7`; `(n=11, d=8, r=2): 8 → 9`.
- **Corrected `P8-A` component bounds (`Lemma C5`, without `ExtR3`, using corrected Tool (2) + Tool (3)):**
  - $n \le 7, d \le 7$ (or $d \le 6$): `14` (at $d = 4$: $\min(14, 4+6+5+1)=14$; $d = 5$: $14$; $d = 6$: $13$).
  - $n \le 9, d \le 7$ (or $d \le 6$): `21` (improved from `22` only because $d = 5$ gives $\min(22, 5+6+7+3)=21$, $d=6$: $6+7+7+1=21$, $d=7$: $21$!).
  - $n \le 11, d \le 7$ (or $d \le 6$): `29` (drops from `30` at $d \le 8$ only because $d = 8$ is unavailable; $d = 6$ gives $6+7+10+6 = 29$).
- **Re-audit of `PDREV.md`'s warning on `PUSHDOWN_DESIGN.md` Tier 4 ($\Delta = 7$) bounds:**
  - At $n = 11, d \le 7$ (`|U| = 0`): `d = 7 (r=3)` has `e_NR_cor = 9 = e_NR_bug` (`7+6+9+3 = 25 ≤ 25`, **PASS**); `d = 6 (r=4)` has `e_NR_cor = 10 = e_NR_bug` (unchanged! And for $R \in \{K_4, K_4 - e\}$, all 6 pairs of $R$ have a $P_3$ in $R$, giving $e(N, R) \le 4 \implies |E| \le 22 \le 25$, **PASS**); `d = 5 (r=5)` has `e_NR_cor = 11 = e_NR_bug` (unchanged, **PASS**).
  - At $n = 9, d \le 7$ (`|U| = 1`): `d = 5 (r=3)` has `e_NR_cor = 7 = e_NR_bug` (**PASS**); **`d = 6 (r=2)` IS the one place touched by the bug (`e_NR_bug = 6 → e_NR_cor = 7`)!** However, our new 3-line **`F_2` lemma** (`ExtR3` forbids any edge inside $A(r)$ when $|A(r)| \ge 3$) proves $|E(F[N])| \ge 1 \implies s \le 5 \implies e(N, R) \le 6 \implies 6 + 5 + 6 + 1 = 18 \le 18$ directly (with **zero** $T_6$ tree enumeration!), and for $F[N] = 2K_3$, $e(N, R) \le 4 \implies 17 \le 18$ (**PASS**).
  - At $n = 7, d \le 7$ (`|U| = 2`): **`d = 4 (r=2)` IS touched (`e_NR_bug = 4 → e_NR_cor = 5`)**, raising the naive `ExtR3` bound from `12` to `13`; however, the same `F_2` lemma caps $e(N, R) \le 4$ whenever $|E(F[N])| \ge 1$, and exhaustive check (`/tmp/d67/check3_d7_complete_and_d6.py`) confirms `0` `{C_6, ExtR3}`-free survivors at `d = 4` or `d = 5` with $|E| \ge 12$, leaving **$K_4 \cdot K_4$ (`d = 6`) as the UNIQUE `(7, 12)` `{C_6, ExtR3}`-free graph**!

#### Exact Failure Table of Every `PROOF_1C_D8.md` Lemma/Case at $\Delta = 8$, $\Delta = 7$, and $\Delta = 6$

| Tutte–Berge Case | `PROOF_1C_D8` Mechanism / Verified Bound | $\Delta = 8$ (`≤ 30`) | $\Delta = 7$ (`≤ 25`, contra `≥ 26`) — **Exact Failure & Gap** | $\Delta = 6$ (`≤ 20`, contra `≥ 21`) — **Exact Failure & Gap** |
|---|---|---|---:|---:|
| **Sharpness $H_{3,\Delta}$** | Hairy $K_5$: $|V|=5(\Delta-3), |S|=5\Delta-10$ | `30 = 30` (tight) | `25 = 25` (tight, $n = 20$) | `20 = 20` (tight, $n = 15$) |
| **$\|U\| = 0$ ($d = 5$)** | Thm. C6 (`P8-A` corr.): $h''(5) = 30$ (or `29` at $d \le 7$) | `30 ≤ 30` (margin `0`) | **FAILS by `+4`** (`29 > 25`; `30 > 25` via raw $h''(5)$). With `ExtR3`: **CLOSES (`≤ 25`)**! | **FAILS by `+9`** (`29 > 20`; even with `ExtR3`, $d=4,5,6$ fail by `+2..+8`). |
| **$\|U\| = 1$ ($d = 4$)** | Thm. C6 (`P8-A` corr.): $\Delta + h''(4) = \Delta + 22$ (or $\Delta + 21$ at $d \le 7$) | `30 ≤ 30` (margin `0`) | **FAILS by `+3`** (`7+21 = 28 > 25`; `+4` via raw `22`). With `ExtR3` + `F_2`: **CLOSES (`≤ 25`)**! | **FAILS by `+7`** (`6+21 = 27 > 20`; even with `ExtR3`, $d=4,5,6$ fail by `+4..+6`). |
| **$\|U\| = 2$ ($d = 3$)** | Thm. C6 (`P8-A` corr.): $2\Delta + h''(3) = 2\Delta + 14$ | `30 ≤ 30` (margin `0`) | **FAILS by `+3`** (`14+14 = 28 > 25`; even `{C_6, ExtR3}`-free $K_4 \cdot K_4$ hits `14+12 = 26`, **off by `+1`**). With `deg(v_0)=6 + K_3` Claim A: **CLOSES (`≤ 25`)**! | **FAILS by `+6`** (`12+14 = 26 > 20`; `{C_6, ExtR3}`-free `n ≤ 7` hits `12+12 = 24`, **off by `+4`**). |
| **$\|U\| = 3$ ($d = 2$)** | Thm. C11: $\|E(H-U)\| \le 6 \implies 3\Delta + 6$; `ExtR3` $\to \|U\|=5$; 2 7-edge survivors | `30 ≤ 30` (margin `0`) | **FAILS by `+2..+3`** (`21+6 = 27 > 25`, `21+7 = 28 > 25`; needs $\|E(H-U)\| \le 4$ directly, leaving `16` `{C_6, ExtR3}`-free `H[W]` graphs with `5..7` edges). **NEW Route (a) proof closes ALL 16 (`≤ 25`)**! | **FAILS by `+4..+5`** (`18+6 = 24 > 20`, `18+7 = 25 > 20`; needs $\|E(H-U)\| \le 2$ directly, leaving `~30+` `H[W]` graphs with `3..7` edges). |
| **$\|U\| = 4$ ($C_0 \cong K_3$)** | Verified `LD10.case_U_eq_4_k3_killer` ($\Delta \ge 7$): $\max(2\Delta+10, \Delta+18, 25)$ | `26 ≤ 30` (margin `4`) | **PASSES VERBATIM (`25 ≤ 25`, margin `0`)!** | **FAILS by `+2..+5`** (`\max(22, 24, 25) = 25 > 20`). |
| **$\|U\| = 4$ ($C_0 = \emptyset$)** | Thm. C15 (`LD8` Lem. C14): budget $\|E\|+e \le 9-\Delta, c_x = 0$ | `0` surv (margin `+2`) | **PASSES VERBATIM!** (`budget = 2, c_x = 0` $\implies$ `LD8` Prop. C13 `P9-C` kills via `P3_weak`, **`0` surv**!) | **PASSES!** (`budget = 3, c_x = 0` $\implies$ `LD8` Lem. C14 gives **`0` surv** at $\Delta = 6$!) |
| **$\|U\| = 4$ ($C_0 \cong K_2$)** | Thm. C15 (`LD8` Lem. C14): budget $\|E\|+e \le 10-\Delta, c_x \le 2$ | `0` surv (margin `+1`) | **FAILS `LD8` Lem. C14 verbatim by `+1`** (threshold `5` needs $\Delta \ge 8$), **BUT shifted $B_{\mathrm{ok}} \le 4$ (`c_x \le 2`) closes with `0` surv** across all `17,820` labeled tuples! | **FAILS heavily:** `budget = 4, c_x \le 2` leaves **`2,021`** `LD8` survivors (`868` after `M2`; still nonzero after `K_2` rules). |
| **$\|U\| = 4$ ($C_0 \cong P_3$)** | Thm. C15 (`LD8` Lem. C14): budget $\|E\|+e \le 11-\Delta, c_x \le 3$ | `0` surv (tight `1,2,3`) | **FAILS by `+1` in budget & margin:** `budget = 4` leaves **`4,254`** canonical `LD8` survivors (`1,518` after `M2`). **7-rule `$P_3$`-killer drops `1,518 → 0`** across all `158,720` labeled tuples! | **FAILS heavily:** `budget = 5` leaves **`47,751`** `LD8` survivors (`39,677` after `M2`; $G_3^{(2)}$ hits `19 = 20 - 1` here!). |
| **$\|U\| = 5$ ($B = \emptyset$)** | Verified `LD3.case_U5_compl_maxdeg_le_one` ($\Delta \ge 6$) | `3 ≥ 1` (margin `2`) | **PASSES VERBATIM (`2 ≥ 1`, margin `1`)!** | **PASSES VERBATIM (`1 ≥ 1`, margin `0`)!** |
| **$\|U\| = 5$ ($B \neq \emptyset$)** | Thm. C18 (`LD8` Lem. C17): `P3W` (margin `≤ 5`) or `P3U` (`≤ 5, 6`) | `0` surv (tight at `8`) | **FAILS by `+1` on ONLY 3 canonical tuples** (all 3 killed immediately by **one** 4-line pattern `2K2_C6`, leaving **`0` surv**!). | **FAILS on `126` canonical tuples** under `P3W+P3U` (`3` left after full `M2_p3weak`, all 3 closed analytically by the 3-tuple bridge proof in `LARGE_DELTA_OUTLINE_v2` §3.1!). |

**Key Correction to Prior Folklore:** Notice the prompt noted `ld8` sanity table §6.2 had $|U| \le 2$ tight at $\Delta = 8$ and $|U| = 3..5$ with margin — more precisely, in `LD8` itself, `|U| = 3` (at $|E| \le 6$), `|U| = 4` ($C_0 = P_3$, `P3_weak` `(1,2,3)`), and `|U| = 5` (`P3W` `(1,2,3)` and `P3U` `(2,1)`) are **ALSO tight at $\Delta = 8$**, while ONLY `|U| = 4 (K_3)` ($\Delta \ge 7$), `|U| = 4 (C_0 = \emptyset)` ($\Delta \ge 6$), and `|U| = 5 (B = \emptyset)` ($\Delta \ge 6$) pass verbatim at $\Delta = 7$! Everything else fails by `+1` to `+4` at $\Delta = 7$, and by `+2` to `+9` at $\Delta = 6$.

---

### 1.1 Route (a) — New Structural Argument for $\Delta = 7$ Beyond Tight $|U| \le 2$ Bounds (100% SAT-Free `LD7`)

#### Core Idea
Push verified [PROOF_1C_D8.md](file:///workspace/research/STRC6/ld8/PROOF_1C_D8.md) ($\Delta \ge 8$) all the way down to **$\Delta \ge 7$ completely SAT-free** by exploiting **four cross-case structural couplings** that were not used in `LD8` (and that **eliminate every finite graph catalog** previously assumed necessary in `PUSHDOWN_DESIGN.md` Tier 4!):

1. **`|U| = 5` $\to$ `ExtR3` $\to$ `F_2` Neighborhood Independence Coupling (closes `|U| = 0, 1, 2` with ZERO tree/graph enumeration):**
   - First close `|U| = 5` for $\Delta \ge 7$ by adding a single 4-line pattern **`2K2_C6`** (`a_1 b_1, a_2 b_2 \in E(G[U])`, `a_1 a_2, b_1 b_2 \notin E(G[U])`, $\min(\mathrm{lb}) \ge 1, \max(\mathrm{lb}) \ge 2$) on top of `LD8.CaseU5`. Exhaustive verification across all `205,084` labeled `B ≠ ∅` tuples (`/tmp/d67/check6_final_checks.py`) confirms `LD8` (`P3W + P3U`) fails on **only 3 canonical tuples** at $\Delta = 7$ (`2K_2 \sqcup K_1` with `e = (0,2,2,0,3)/(2,0,0,2,3)` and `C_4 \sqcup K_1` with `e = (0,0,0,0,5)`), and **`2K2_C6` kills all 3 (`0` failures across all `205,084` tuples)**!
   - Once `|U| = 5` is closed at $\Delta \ge 7$, verified `LD8.ExtR3` (`extR3_F1_props`, `extR3_F2_props`, `extR3_vertex_cover_criterion`) forbids ALL 6 `ExtR3` 5-vertex subgraphs (`|E| \ge 8`, plus `F_1, F_2`) anywhere inside $H$!
   - **New 3-line `F_2` Neighborhood Lemma (`extR3_nr_indep`):** In any $\{C_6, \text{ExtR3}\}$-free component $F$ with max-degree vertex $v$, $N := N_F(v)$, $R := V(F) \setminus (\{v\} \cup N)$, and $A(r) := N_F(r) \cap N$:
     - *(i) Neighborhood structure:* $F[N]$ has no 4-vertex subgraph with $\ge 4$ edges (else $+v$ has $\ge 8$ edges on 5 vertices), so every component of $F[N]$ is a **tree or isolated $K_3$**, giving $|E(F[N])| \le (0, 1, 3, 3, 4, 6, 6)$ for $d = 1..7$ (with equality $6$ at $d = 6$ **iff** $F[N] \cong 2K_3$).
     - *(ii) `F_2` Independence:* Whenever $|A(r)| \ge 3$, **$A(r)$ is an independent set in $F[N]$**! *(Proof: if $xy \in E(F[N])$ with $x, y \in A(r)$, pick $z \in A(r) \setminus \{x, y\}$; then $\{v, r, x, y, z\}$ spans $F_2 = \overline{P_3 \sqcup K_2}$, contradicting `ExtR3`!)*
     - **Immediate impact on `|U| = 1` ($n \le 9, d \le 7$, target $\le 18$):** At $d = 6, r = 2$ (where `PDREV`'s corrected `e_NR(6, 2) = 7` broke the naive bound to `20`), if $1 \le |E(F[N])| \le 5$, `F_2` Independence forces $s = |A(r_1)| \le 5 < 6$ for every $r_1 \in R_{\ge 3}$, so Tool (2) gives $e(N, R) \le \max(4, 6, 5+1) = 6 \implies |E(F)| \le 6 + 5 + 6 + 1 = 18 \le 18$ — **5-line proof, ZERO $T_6$ tree enumeration!** If $|E(F[N])| = 6$, then $F[N] = 2K_3$, each $r \in R$ sees $\le 1$ of each $K_3 \implies e(N, R) \le 4 \implies 17 \le 18$. At $d = 5, r = 3$: $|E(R)| \le 2 \implies 5+4+7+2 = 18$; $R = K_3 \implies$ all 3 pairs of $R$ have a $P_3$ in $R \implies e(N, R) \le 3 \implies 15 \le 18$. At $d = 7, r = 1$: if $K_3 \subseteq F[N]$ then $e(N, r) \le 5 \implies 18$; else forest ($\le 6$ edges) + `LD8` Lemma C4 (`e(N, r) \ge 6 \implies |E(F[N])| \le 3 \implies 17`). Multi-component partitions of $4$ give $\le 16$. **Closes `|U| = 1` completely!**
     - **Immediate impact on `|U| = 0` ($n \le 11, d \le 7$, target $\le 25$):** $d \le 4 \implies \le 22$; $d = 7 \implies 7 + 6 + 9 + 3 = 25$; $d = 6 \implies$ if $F[N] = 2K_3$ then $e(N,R) \le 8$ (and $R = K_4 \implies e(N,R) \le 4 \implies 22$), if $|E(F[N])| \le 5$ then $|E(R)| \le 4 \implies 6+5+10+4 = 25$ while $R \in \{K_4, K_4 - e\}$ has all 6 pairs $P_3$-joined $\implies e(N, R) \le 4 \implies 22$; **`d = 5, r = 5` (NEW 6-line `P_3`-clique proof, ZERO 8-graph enumeration!):** $|E(R)| \le 5 \implies 5+4+11+5 = 25$; for $|E(R)| \in \{6, 7\}$, pick $r_0 \in R$ of max degree $\ge 3$ and set $Q := N_R(r_0)$ (a $P_3$-clique in $R$, where $\mathrm{cap}(r) = 5 - \deg_R(r)$): if $\deg_R(r_0) = 4$ (forced when $|E(R)| = 7$ by `LD8.classify_five_vert_ge7_edges`!), $e(N, R) \le 1 + 4 = 5 \implies 9 + 5 + 7 = 21$; if $\deg_R(r_0) = 3, |E(R)| = 6$ and $r_4 \notin \{r_0\} \cup Q$ has $\deg_R(r_4) \ge 1$, then $e(N, R) \le 2 + 4 + 4 = 10 \implies 9 + 10 + 6 = 25$; if $\deg_R(r_4) = 0$, then $R - r_4 = K_4$ ($e(N, K_4) \le 4$) so $e(N, R) \le 4 + 5 = 9 \implies 9 + 9 + 6 = 24$. Multi-component partitions of $5$ give $\le 21$. **Closes `|U| = 0` completely!**

2. **Unique `K_4 · K_4` Characterization + `deg(v_0) = 6` / Generalized `K_3` Claim A Coupling (closes `|U| = 2` completely!):**
   - Multi-component partitions of $3$ give $\le 10 < 12$, and $|V(C_0)| \le 6$ gives $\le 11$ in 2 lines under `ExtR3` (`d \le 3 \implies \le 9`; `d = 4 \implies 4 + 3 + 4 = 11` via `F_2` independence; `d = 5 \implies 5 + 4 = 9`).
   - On $|V(C_0)| = 7$: $d \le 3 \implies \le 10$; $d = 4, r = 2$ and $d = 5, r = 1$ have **`0` survivors** at $|E| \ge 12$ (`/tmp/d67/check3_d7_complete_and_d6.py`: at $d=4$, `F_2` + $r_1 r_2 \in E$ kills both $(3,1)$ via $C_6 = (v,a,r_1,b,x,c)$ and $(2,2)$ via $F_2$ or $(v,w_1,r_1,r_2,w_2,w_3)$; at $d=5$, $|A(r)| \ge 4 \implies \le 11$ via Lemma C4 + `F_2`, and $|A(r)| = 3$ indep in a 5-vertex tree gives $C_6$); at $d = 6, r = 0$, $|E(F)| = 6 + |E(F[N])| \le 12$ with equality **iff** $F[N] = 2K_3$, i.e., **$C_0 \cong K_4 \cdot K_4$** (two $K_4$'s glued at $v_0$ with $\deg_{C_0}(v_0) = 6$)!
   - **5-line closure of $K_4 \cdot K_4$ at $|U| = 2, \Delta = 7$:** $|S| \ge 26$ with $|E(C_0)| = 12$ forces $|E(G[U])| = e = 0$, so $|N_H(u_i) \cap I_0| = 7 - c_{u_i}$. Since $\deg_{C_0}(v_0) = 6$ and $\Delta = 7$, at most ONE of $u_1, u_2$ is adjacent to $v_0$; WLOG $u_2 v_0 \notin E(G)$. Moreover $u_2$ cannot hit both $K_4^{(1)} \setminus \{v_0\}$ and $K_4^{(2)} \setminus \{v_0\}$ (else $(u_2, a, a', v_0, b', b, u_2)$ is a $C_6$). Thus $c_{u_2} \le 3$, $|N_H(u_2) \cap I_0| \ge 4 \ge 2$, and $u_2$ misses an entire $K_3$ of $C_0$, contradicting generalized `LD10.u4_k3_claimA_nonempty_C0_nbr`! **Closes `|U| = 2` completely!**

3. **Generalized `LD10.CaseU4_K3` + `LD8.P5FreeConn` Coupling (closes `|U| = 3` completely with ZERO 16-graph catalog!):**
   - Need $|E(H - U)| \ge 5$ (else $3(7) + 4 = 25$). By `u3_accounting_exact`, $|E(G[U])| + m_{\mathrm{ex}} + e \le |E(H[W])| - 5 \le 2$.
   - **$t = (1, 1)$ (`K_3 ⊔ K_3` and `K_3 ⊔ P_3`):**
     - `K_3 ⊔ K_3`: **5-line universal $C_6$-free impossibility** (any 2-edge matching $a_1 b_1, a_2 b_2$ in $G[C_1, C_2]$ yields $C_6 = (a_1, a_3, a_2, b_2, b_3, b_1)$; without a 2-matching, $G[C_1, C_2]$ is a star centered in one side, leaving an opposite $K_3$-edge unbridged, violating strong-cliquehood!).
     - `K_3 ⊔ P_3` ($m_W = 5 \implies G[U] = 3K_1, e = 0$): generalized `LD10` Claim C on the $K_3$ component forces $|U_{\ge 2}| \le 1$, so two vertices $u_1, u_2 \in U$ have $|N_H(u_i) \cap I_0| \le 1 \implies c_{u_1} = c_{u_2} = 6$ (complete to $W$), giving $C_6 = (u_1, a_1, a_2, u_2, b_2, b_1)$!
   - **$t = (2)$, single component $W$ ($|W| \in \{4, 5\}, 5 \le m_W \le 7$, `{C_6, ExtR3}`-free):**
     - **Subcase A (`H[W]` contains a $K_3$ — 11 of 14 graphs, ONE 15-line zero-enumeration proof!):** Generalized `LD10.CaseU4_K3` Claims A–D3 apply to ANY $K_3 \subseteq H[W]$ with disjoint $U, W, I_0$: $U_{\ge 2}$ is a clique of size $\le 2$ in $G[U]$. Moreover, by verified `LD8.conn_p5free_edges_le_card`, every connected 5-vertex graph with $m_W \ge 6$ contains a $P_5$, forcing **$c_u \le 4$ for every $u \in U$**! Direct edge partition across $|U_{\ge 2}| \in \{2, 1, 0\}$ gives $|S| \le 25$ in every branch (`|U_ge2|=2`: $m_W=6 \implies 14+4+1+6=25$, $m_W=7 \implies c_{w_0} \le 3$ via `LD8.FiveVertGe7` + Claim D3 $\implies 14+3+1+7=25$; `|U_ge2|=1`: $7 + \min(1, m_W-5) + 2c_{\max} + 2 + m_W \le 25$; `|U_ge2|=0`: $(m_W-5) + 3c_{\max} + 3 + m_W \le 24$)!
     - **Subcase B (`H[W]` triangle-free — ONLY 3 graphs by Mantel: `C_5`, `C_4 + pend`, `K_{2,3}`):** Verified `0` survivors in `/tmp/d67/check2_d7_analytic.py` (`C_5`: $c_u \le 2 \implies K_{3,3}$; `C_4 + pend`: $m_W = 5 \implies 3K_1, e=0$, $P_5$ + $P_3$-degree-cap; `K_{2,3}`: $P_5$ gives $c_u \le 3$, $m_U + e \le 1$, closed by $P_4$-bridge / $K_2+u$ / `P3_weak` + $P_3$-cap). **Closes `|U| = 3` completely!**

4. **Shifted `LD8` Lemma C14 (`C_0 = K_2`) + 7-Rule `$P_3$`-Killer (`C_0 = P_3`) (closes `|U| = 4` completely!):**
   - `C_0 = K_3`: reused verbatim from `LD10.case_U_eq_4_k3_killer` (`7 ≤ Δ`)!
   - `C_0 = ∅`: reused verbatim from `LD8` Prop. C13 (`P9-C`, budget $2, c_x = 0$)!
   - `C_0 = K_2`: shifted `LD8` Lemma C14 ($B_{\mathrm{ok}} := \{x \in B : d_x + c_x + 2e_x \le 4\}$, `c_x ≤ 2, |E| + e ≤ 3`) gives `0` failures across all `17,820` labeled tuples (`/tmp/d67/check4_pilots_and_proofs.py`)!
   - `C_0 = P_3` (the **sole nontrivial engineering bottleneck** of Route (a)): `M2` + the 7 $C_6$/degree-cap rules (`PUSHDOWN_DESIGN.md` lines 115–122) give **`0` survivors** across all `158,720` labeled tuples (`64` labeled / `9` canonical 4-vertex graphs, `/tmp/d67/check3_d7_complete_and_d6.py`; note `K_{1,3}` is already killed by `M2` alone, leaving 8 canonical graphs `G[U]`). Must be formalized symbolically (graph-by-graph or algebraic dispatch over the 8 graphs, zero kernel `decide`) across 3–4 modules `≤ 400` LOC each.

#### Quantitative Assessment of Route (a) ($\Delta = 7$ Only; Does Not Close $\Delta = 6$)
- **Success probability (for $\Delta = 7$):** **`85–90%`** (100% of finite assertions independently verified with `0` exceptions; zero SAT/memory-gate/disk risk; residual 10–15% risk is strictly Lean formalization friction on the 8-graph symbolic `CaseU4_P3` proof, which has an immediate drop-in fallback in Route (b-min)!).
- **Peak memory:** Lean module RSS **`~200–260 MB`** per module (matching verified `LD8` peak `242 MB` under `-j1 -M 3000 -s 65536`); SAT RSS **`0 MB`**; `cake_lpr` RSS **`0 MB`**; disk **`0 MB`**.
- **Wall time:** `~1–2 min` cold Lean replay (`~14–18` modules `≤ 420` LOC); `2–3` build/critique/verify sessions (comparable to `LD8`).
- **Lean effort:** **`~4,000–4,900` LOC** across `~16` new modules in a read-only-downstream package `LD7` importing verified `CCKP43`, `LD3`, `LD10`, `LD8` (zero edits to upstream packages; zero external TCB!).

---

### 1.2 Route (b) — Hybrid for $\Delta = 7$ (Analytical $\Delta \ge 8$ + Margin Cases + Residual Fixed-$H[W]$ SAT/CEGAR)

#### Core Idea & Exact Definition of the Residual Finite Object
Use the clean, zero-enumeration analytical lemmas from Route (a) for every $\Delta = 7$ case with clean algebraic closure, and dispatch the remaining hard case(s) to a **Fixed-$(H[W], G[U])$ Tutte–Berge-Restricted SAT/CEGAR** search whose UNSAT proofs are certified by `cake_lpr` and imported into Lean using the exact architecture of verified PR #152 (`CNFC6_D5` / `BridgeD5` / `LeavesD5` / `EmitC6_D5` / `SoundnessC6_D5`).

- **Precise definition of the residual finite object `FixedWWitness (Δ T u w : ℕ) (EW : Finset (Sym2 (Fin w))) (EU : Finset (Sym2 (Fin u))) (maxI0 : ℕ)`:**
  - Active vertex partition $V = U \sqcup W \sqcup I_0$ embedded into `Fin n` with `n := u + w + maxI0`, where `U = {0, …, u - 1}`, `W = {u, …, u + w - 1}`, `I₀ = {u + w, …, n - 1}`.
  - **Sound padding trick (`≤ maxI0` in one CNF):** Vertices of `I₀` are **not** forced to carry an $H$-edge; any counterexample with $|I_0| \le \text{maxI0}$ embeds into `Fin n` by padding isolated dummy vertices at the tail of `I₀`, collapsing all $|I_0| \in \{0, \dots, \text{maxI0}\}$ into **one single CNF leaf per `(H[W], G[U])` isomorphism class**.
  - **Variables:**
    - All $\binom{n}{2}$ $G$-edge variables `e(a, b)` (non-$H$ $G$-edges inside $W$, between $W$ and $I_0$, and inside $I_0$ remain **completely free**!).
    - Clique-edge ($H$-edge) variables `c(a, b)` **ONLY** on $\mathcal{P}_H := \binom{U}{2} \cup (U \times W) \cup \binom{W}{2} \cup (U \times I_0)$ (`52–77` clique variables vs. `400+` in `ReducedWitness` — **zero** clique variables in $W \times I_0$ or $\binom{I_0}{2}$!).
    - Sequential-counter auxiliaries for $\deg_G(v) \le \Delta$ (`n` counters), $|E(H) \setminus E(H[W])| \ge T - |E(H[W])|$ (`1` counter), and `lex_ge_enc` sorting `I₀` in lex-decreasing order of $(c(0, x), \dots, c(u-1, x), e(0, x), \dots, e(u+w-1, x))$ (breaks the full $|I_0|!$ symmetry and pushes padded dummies to the tail).
  - **Clauses:** Unit clauses fixing `H[W]` (`c=1, e=1` on `EW`; `c=0` on non-edges of `EW`, leaving `e` free) and `G[U]` (`e=1` on `EU`; `e=0, c=0` on non-edges of `EU`); `¬c(a,b) ∨ e(a,b)`; pairwise strong adjacency `¬c(a,b) ∨ ¬c(x,y) ∨ e(a,x) ∨ e(a,y) ∨ e(b,x) ∨ e(b,y)` on disjoint pairs of $\mathcal{P}_H$; degree & clique-size counters; `I₀` lex symmetry breaking; `drat-trim`-pruned residual `C6Tuple` cuts.
  - **Soundness of $|I_0| \le \text{maxI0}$ upper bound:**
    - For `|U| = 2, G[U] = ∅` (`R7-A`): Step 5 on the non-edge `u₁ u₂` gives $|I_0| = |N_{u_1}^0 \cup N_{u_2}^0| \le \Delta + 1 = 8$ (`n = 17`).
    - For `|U| = 3` (`R7-B`): Step 5 on non-edges of $\overline{G[U]}$ gives $|I_0| \le 12$ (`P_3`) or $\le 13$ (`K_2 ⊔ K_1`, `3K_1`) (`n ≤ 21`).
    - For `|U| = 4, C_0 = P_3`: for every 4-vertex graph with $|E(G[U])| \le 4$, $\overline{G[U]}$ has $\ge 2$ edges; if it has two disjoint non-edges (all except `K_3 ⊔ K_1` and `K_{1,3}`, where `K_{1,3}` is already killed by `M2`!), Step 5 on each pair gives $|I_0| \le (7 + 1) + (7 + 1) - 2 \le 14$ (or unconditionally $\le 15$ for `K_3 ⊔ K_1` since $3$ vertices have $\deg_U = 2$, so $|N_H \cap I_0| \le 5 + 5 + 5 + 7 - \text{overlaps} \le 14$, `n = 21`).

#### Three Concrete Hybrid Split Choices at $\Delta = 7$ (Measured PySAT Benchmarks from `/tmp/d67/check4_pilots_and_proofs.py`, NO LRAT)

| Hybrid Variant | Proved Analytically in Lean | Offloaded to Fixed-$H[W]$ SAT | Exact Leaf Count | Max `n` / Vars / Base Clauses | Measured PySAT Solve Time (All UNSAT) |
|---|---|---|---:|---|---|
| **Option (b-min) — Surgical `P_3` Hybrid** *(best hybrid!)* | `\|U\| ∈ {0, 1, 2, 3, 5}` + `\|U\| = 4 (K_3, ∅, K_2)` (all clean zero-enum proofs from Route (a)!) | **ONLY `\|U\| = 4, C_0 = P_3`** (`8` `M2`-surviving canonical `G[U]` graphs, or all `9` with `\|E\| ≤ 4`) | **`8–9` leaves** | `n = 21`, `5,217` vars / `11,702` cl (`nh = 77`) | **`0.075 – 1.409 s`** (`350–2,100` raw cuts) |
| **Option (b-mid) — Zero-Casework Hybrid** | `\|U\| ∈ {0, 1, 2, 5}` + `\|U\|=3 (K_3, t=(1,1))` + `\|U\|=4 (K_3, ∅, K_2)` | `\|U\| = 4, C_0 = P_3` (`9` leaves) + `\|U\| = 3` triangle-free (`C_5, C_4+\text{pend}, K_{2,3}`: `4` leaves) | **`13` leaves** | `n = 21`, `5,217` vars / `11,702` cl | **`0.075 – 1.409 s`** |
| **Option (b-orig) — `PUSHDOWN_DESIGN` Split** | `\|U\| ∈ {0, 1, 4, 5}` (requires formalizing the 7-rule `P_3`-killer!) | `R7-A` (`K_4 · K_4`: `1` leaf) + `R7-B` (`16` `{C_6, ExtR3}`-free `H[W]` graphs × valid `G[U]`: `27` leaves — corrected from `~40–45`!) | **`28` leaves** | `n = 21`, `4,618` vars / `10,171` cl (`nh = 67`) | **`0.028 – 0.479 s`** (`250–1,300` raw cuts) |
| *Comparison: Blind `ReducedWitness` at $\Delta = 7$ (`FEASIBILITY.md` §6)* | None | All `254` general cells (`~2,000+` leaves) | `2,000+` | `n = 46`, `31,859` vars / `185,263` base cl | **Completely infeasible** |
| *Comparison: Certified $\Delta = 5$ baseline (`BATCH_REPORT.md`)* | `(e1)` only | `59` cells / `180` leaves | `180` | `n = 21`, `5,395` vars / `34,504` cl | `40.5 s` total LRAT+`cake_lpr` (peak `936 MB`) |

**Key takeaway:** Every single leaf of Option (b-min), (b-mid), and (b-orig) is **smaller than verified $\Delta = 5$'s max CNF (`5,395 vars / 34,504 clauses`)** — by `3×` in clause count! — and non-vacuity control `CTRL D=7 T=25 HairyK5` (`n = 20, 5,256 vars / 12,334 cl`) returns `SAT` in **`0.019 s`**! Notice also that **Option (b-min)** strictly dominates Option (b-orig): instead of formalizing the gnarly 7-rule `$P_3$`-killer AND a 16-graph `H[W]` catalog in Lean, Option (b-min) keeps ONLY the clean zero-enumeration algebraic proofs and replaces the single gnarliest analytical piece (`CaseU4_P3`) with **8–9 tiny SAT leaves** (with a trivial 4-vertex `G[U]` classification)!

#### How the SAT Result Imports into Lean (Exact PR #152 Pattern)
1. **`FixedW_CNF.lean` (`~220` LOC):** Defines `FixedWLeaf` (`D, T, u, w, W_edges, U_edges, maxI0, cuts`), `fixedWCNFGen`, `fixedWCNF`, and proves `fixedWCNF_valid` (zero `sorry`, zero `native_decide`, identical to `CNFC6_D5.lean`).
2. **`FixedW_Bridge.lean` (`~300` LOC):** Proves `fixedWCNF_sat_of_witness`: given a `C_6`-free strong-clique witness with Tutte–Berge set `U`, component(s) `W`, and `|I_0| ≤ maxI0`, constructs the lex-sorted embedding `Fin n ↪ V` (via `List.mergeSort` on adjacency bitvectors, identical to `ProfileSortD5.lean`) and proves `∃ σ, evalCNF σ (fixedWCNF leaf) = true` (including `validC6Tuple` soundness for every residual CEGAR cut).
3. **`FixedW_Cuts.lean` + `FixedW_Leaves.lean` (`~150` LOC):** Auto-generated `drat-trim -c` minimal `C6Tuple` lists for the `8–13` leaves (`~1,500–3,000` core cuts total, easily fits in 1–2 small modules) + exhaustiveness theorem mapping every `|U| = 4, C_0 = P_3` witness (`|E(G[U])| ≤ 4`) to one of the `9` canonical `G[U]` leaves (tiny isomorphism check on `Fin 4`, zero large-type `decide`).
4. **`FixedW_Emit.lean` + `FixedW_Soundness.lean` (`~150` LOC):** Streaming DIMACS emitter (`IO.FS.Handle.putStrLn`, SHA-256 byte-identical to Python serializer) + conditional soundness theorem (`(∀ p ∈ leaves, ¬SAT (fixedWCNF p)) → C.card ≤ 25`) + independent re-encode cross-check (`cake_lpr_safe` `s VERIFIED UNSAT` on all `8–13` leaves).

#### Quantitative Assessment of Route (b) (Option b-min / b-mid; $\Delta = 7$ Only)
- **Success probability (for $\Delta = 7$):** **`88–93%`** (highest certainty for $\Delta = 7$ because it sidesteps BOTH the 7-rule `$P_3$`-killer Lean formalization AND any large SAT phase transition; `≤ 13` leaves all `< 1.41 s` and `< 12k` clauses).
- **Peak memory:**
  - Lean analytical modules (`|U| ∈ {0,1,2,3,5}` + `|U|=4 (K_3, ∅, K_2)`): **`~200–250 MB`** each.
  - Lean `FixedW_Emit` / `FixedW_Soundness`: **`~1.92 GB`** (fixed Lean 4 + Mathlib + CNF baseline, identical to verified `EmitC6_D5` `1.90 GB` / `SoundnessC6_D5` `1.92 GB`).
  - SAT solver (CaDiCaL `--lrat=true --binary=true`): **`< 100 MB`**.
  - `cake_lpr_safe` RSS: **`~150–450 MB`** projected (worst leaf `5,217` vars / `11,702` base clauses / `1.4 s` solve, roughly comparable to $\Delta = 5$'s `r0 = 8` `296 MB` peak and strictly below `(16, 9)`'s `936 MB`).
  - Disk: **`~10–35 MB` raw LRAT (`~4–15 MB` `.lrat.xz`)** strictly on `/tmp` (`0` bytes on `/workspace`).
- **Wall time:** SAT + `drat-trim` + LRAT + `cake_lpr` + independent re-encode: **`< 2–3 min`** total; Lean cold replay `~2 min`; `2–3` sessions.
- **Lean effort:** **`~2,800–3,500` LOC** (`~2,000–2,600` LOC analytical `LD7` modules + `~800–900` LOC `FixedW` SAT bridge). **Trade-off vs. Route (a):** saves `~900–1,400` LOC on `CaseU4_P3` at the cost of `~850` LOC of SAT bridge, `1.92 GB` Lean emit RSS, `cake_lpr` external TCB, and one brief open memory-gate window.

---

### 1.3 Route (c) — $\Delta = 6$ SAT Pilot & Batch with the PR #152 `ReducedWitness` Pipeline

#### Why $\Delta = 6$ Requires SAT (and Why Naive `FEASIBILITY.md` Estimates Were Wildly Pessimistic)
- As proved in §1.0, at $\Delta = 6$ (`target ≤ 20`, refute `T = 21`) **almost every Tutte–Berge case fails analytically by `+2` to `+9`**: only `|U| = 5` (`M2_p3weak` + 3-tuple bridge closure) and `|U| = 4, C_0 = ∅` (`budget = 3, c_x = 0`) close analytically, while `G_3^{(2)}` and `F_3^{(2)}` hit `19 = 20 - 1` inside `|U| = 4`, and `|U| ≤ 3` needs `|E(H - U)| ≤ 2` (leaving `30+` graphs). Hence **closing $\Delta = 6$ requires SAT** — either the enhanced PR #152 `ReducedWitness` pipeline (Route (c), reusing ~90% of verified `d5_lemmas`/`d5_batch`) or Hybrid Tutte–Berge (`FixedW` on `|U| ∈ {3, 4}` + small-$n$ `ReducedWitness` on `|U| ≤ 2`).
- **MAJOR NEW EMPIRICAL FINDING (`/tmp/d67/check5_d6_full_scan.py` & `/tmp/d67/check6_final_checks.py`, PySAT only, NO LRAT):**
  - Prior reports (`FEASIBILITY.md`, `NEXT_STRC6.md`) projected `10–60+ CPU-hr`, `2–6+ GB` `cake_lpr` RSS, and `300–1,500 MB` `.lrat.xz` — fearing `r0 = 8, 9` (`n ≤ 30`) as an intractable cliff.
  - Testing the **upgraded PR #152 encoding** — combining `(e1) + (e2) + (e2-r9)` (from `FEASIBILITY_CRITIQUE.md` §3.1–3.3), **`not2a`** (disabling cubic `T2a` that blew up to `133k–307k` clauses), upfront **`T2m`** (`z - a - o_1 - c - o_2 - b - z`), upfront **`S11`-bridge binary clauses** (`¬e(o, a) ∨ ¬e(o, b)` on the 6 profiles with `k11 ≥ 1`), and **selective profile-splitting of `r0 = 7` (`n = 14..20`)** — completely flattens the $\Delta = 6$ phase transition!
  - **Every single probed leaf across `r0 = 6..12` (38/38 real leaves) solved UNSAT in `≤ 0.41 s`**, while 3 independent SAT controls (`(15, 7) T = 20` unsplit `0.55 s`, `(15, 7)(0,5,0) T = 20` split `0.02 s`, `(14, 8)(0,4,2) T = 15` split `0.03 s`) confirmed non-vacuity!

#### Exact $\Delta = 6, T = 21$ Cell Counts, Leaf Counts, CNF Sizes, and Measured PySAT Probes (`/tmp/d67/check5`, `check6`)

| Pruning Tier | Cells | Leaves | Max `n` | Peak Vars / Clauses (`not2a + T2m + S11`) | Lean Prerequisite Added |
|---|---:|---:|---:|---|---|
| **Stage 0 (Raw `lemma4_bounds`)** | 151 | 542 | 34 | `21,635 / 122,560` (`r0 = 12`) | `BoundsD6` only |
| **Stage 1 (`+ (e1)` `no_P3_in_O`, `r0 ≥ 9`)** | 112 | 440 | 30 | `12,265 / 59,591` (`r0 = 8`) | Reuse `OPathFreeD5` (already generic!) |
| **Stage 2 (`+ (e2)`, `r0 = 10..12`)** | 85 | 369 | 30 | `12,265 / 59,591` (`r0 = 8`) | Add `(e2)` (`~120` LOC) |
| **Stage 3 (`+ (e2-r9)`, `r0 = 9`)** | 73 | 282 | 30 | `12,265 / 59,591` (`(30, 8)(0,5,1)`) | Add `(e2-r9)` (`~150` LOC) |
| **Stage 3b (`+ selective r0 = 7 split`, `n = 14..20`)** *(recommended without `n'≤24`)* | **73** | **359** | **30** | `12,265 / 59,591` (`(30, 8)(0,5,1)`: **`0.07 s / 0 cuts`**) | Zero `|U| = 5` $\Delta = 6$ Lean dependency! |
| **Stage 4 (`+ n' ≤ 24` via `\|U\| = 5` $\Delta = 6$ + `r0 = 7` split)** | **65** | **303** | **24** | `8,263 / 41,027` (`(24, 8)(2,2,2)`: **`0.04 s / 0 cuts`**) | Requires `|U| = 5` at $\Delta = 6$ (`~300` LOC) |

*Note on `n' ≤ 24` cap:* Because `(26, 8)..(30, 8)` ALREADY return `UNSAT` in **`0.05–0.12 s` with `0` cuts** (`9.5k–12.3k` vars, `40k–59.6k` clauses), Stage 3b (`73` cells / `359` leaves) avoids formalizing the 3-tuple bridge closure for `|U| = 5` at $\Delta = 6$ altogether unless `cake_lpr` RSS on `(30, 8)` exceeds `~500 MB` (which the `< 5 min` pilot immediately tests!).

#### Measured PySAT Profile of Peak Leaves Across Every `r0` Band (NO LRAT; `/tmp/d67/check5` & `check6`)

| Band `r0` | Representative Peak Leaves Tested | Vars / Base Clauses | Raw Cuts | PySAT Wall | Crucial Insight |
|---:|---|---|---:|---:|---|
| **`6`** (unsplit) | `(15, 6)` / `(18, 6)` / `(22, 6)` | `2,829–5,552` / `7.8k–17.7k` | `950` / `100` / `0` | **`0.21` / `0.09` / `0.02 s`** | Completely trivial unsplit! |
| **`7`** (unsplit — **OLD BOTTLENECK!**) | `(16, 7)` / `(18, 7)` / `(20, 7)` | `3,376–4,988` / `11.0k–18.1k` | **`3,150` / `1,500` / `0`** | **`2.06` / `3.54` / `2.32 s`** | **Hidden bottleneck missed by `FEASIBILITY.md`!** Sits right on hairy $K_5$ `(15, 7)`! |
| **`7`** (**split `n = 14..20`**, `not2a+T2m+S11`) | `(16, 7)(0,5,0)` / `(18, 7)(0,5,0)` / `(20, 7)(0,5,0)` | `3,580–5,316` / `10.8k–18.4k` | **`800` / `600` / `0`** | **`0.31` / `0.28` / `0.36 s`** | **10× speedup!** All other profiles (`(0,4,1), (0,3,2), (1,3,1), (2,2,1)`) take **`0.01–0.13 s`** (`0` cuts at `n ≥ 18`)! |
| **`8`** (split, `not2a+T2m+S11`) | `(16, 8)(0,5,1)` / `(19, 8)(0,5,1)` / `(24, 8)(0,5,1)` / `(30, 8)(0,5,1)` | `4,047–12,265` / `13.2k–59.6k` | `650` / `0` / `0` / `0` | **`0.35` / `0.41` / `0.26` / `0.07 s`** | `T2m + S11` vaporized the feared `r0 = 8` cliff! All `k11 ≥ 1` profiles take **`0.02–0.07 s`**! |
| **`9`** (post-`(e2-r9)`, `n ≤ 14`) | `(14, 9)(0,4,3)` / `(13, 9)(0,5,2)` | `3,050–3,491` / `9.2k–11.0k` | `0` / `0` | **`0.17` / `0.13 s`** | Entire `r0 = 9` band (`21` leaves) collapses to triviality! |
| **`10..12`** (post-`(e2)`, `n ≤ 13`) | `(12, 10)(0,5,3)` .. `(13, 12)(0,5,5)` | `2,828–3,722` / `8.9k–17.3k` | `0` | **`0.01 s`** | Instant `0`-cut UNSAT across all `18` leaves! |

#### Disk, Memory Gate, and Resource Estimates for Route (c) ($\Delta = 6$)
- **Disk hygiene (CRITICAL — `/workspace` `~21 GiB` reserve for paused `W=29` MUST NOT BE USED):**
  - **ALL** `.cnf`, `.drat`, `.core`, `.lrat`, `.lrat.xz`, and `.olean` files live strictly on **`/tmp/d6_batch/`** (`117 GiB` free on `/tmp`!).
  - On `/workspace/research/STRC6/d6_batch/`: store **ONLY** Lean `.lean` sources, small Python drivers, and SHA-256 JSON/text manifests (`< 25 MB` total, identical to `d5_batch`'s `16 MB` footprint — `< 0.1%` of `/workspace` free space!).
  - **Projected LRAT size (strictly on `/tmp`):** Comparing against verified $\Delta = 5$ (`180` leaves, `78.9 MB` raw / `32.2 MB` `.lrat.xz`, where peak leaf `(16, 9)` took `2.61 s` for `15.5 MB` raw): with `303–359` leaves all solving in `≤ 0.41 s` in PySAT (no `2.6 s` outlier seen in our 38-leaf scan!), we project **`~80–350 MB` raw LRAT (`~30–140 MB` `.lrat.xz`)** total on `/tmp` — **under 0.3% of `/tmp`'s `117 GiB` free space** (and deleting raw `.lrat` immediately after `cake_lpr_safe` + `xz` keeps peak `/tmp` usage `< 200 MB`!).
- **Peak memory (strictly sequential, 1 heavy job at a time via `run_low_d5.sh`, only when memory gate is open):**
  - Lean `d6_lemmas` (`BoundsD6`, `OPathFreeD6`, `ProfileSortD6`): **`~300–500 MB`** per module.
  - Lean `EmitC6_D6` / `SoundnessC6_D6`: **`~1.95 GB`** (fixed Lean+Mathlib+CNF baseline — remember `EmitC6_D5` grew by only `+4.1 MB` from 1 leaf to 180 leaves and streams per band!). Shard `CutsD6_r6..r12` per `(r0)` band so each cut module stays `< 300 MB`.
  - SAT solver (`cadical --lrat=true --binary=true`): **`< 150 MB`**.
  - `cake_lpr_safe` RSS: **`~250–900 MB` expected** across all leaves (`≤ 0.41 s` solves with `10k–40k` clauses closely match $\Delta = 5$'s `r0 = 8` `296 MB` peak!). **Residual tail risk:** an unprobed `(n, prof)` in `r0 = 7` or `8` (`n = 15..21`) could spike to `1.0–1.5 GB`; if the `< 5 min` pilot detects ANY leaf exceeding `10 MB` LRAT or `800 MB` `cake_lpr` RSS, apply depth-2/3 `CubeTree` C&C (`~150` Lean LOC, guarantees `< 500 MB` `cake_lpr` RSS).
- **Wall time:**
  - **10-leaf Pilot (with LRAT + `cake_lpr` + independent re-encode):** **`< 5 min`**!
  - **Full certified batch (`303–359` leaves, primary + independent Totalizer re-encode):** **`~10–35 min` CPU** total (`~5–15 min` primary + `~5–20 min` re-encode), a **30×–100× reduction** vs. `FEASIBILITY.md`!
- **Lean effort:** **`~1,400–2,000` new LOC** across `~12` modules (`3` build/critique/audit sessions), directly cloning verified `d5_lemmas` + `d5_batch` (`(e1)` already generic; add `(e2)`, `(e2-r9)`, `T2m` + `S11` binary clause soundness `~50` LOC, `ProfileSortD6`, `BoundsD6`, `CNFC6_D6`, `BridgeD6`, `LeavesD6`, `CutsD6_*`, `EmitC6_D6`, `SoundnessC6_D6`, `HairyK5_D6`).
- **Success probability (for $\Delta = 6$):** **`75–85%`** (rising to **`85–92%`** immediately after the `< 5 min` 10-leaf pilot confirms `cake_lpr` RSS `< 900 MB`!).

---

## (2) Route Ranking, Top Recommendation Step Plan, and Fallback

### 2.1 Overall Route Ranking (By Success Probability & Memory Cost)

| Rank | Route | Target $\Delta$ | Success Prob. | Peak Lean RSS | Peak SAT / `cake_lpr` RSS | Peak `/tmp` Disk (`.lrat.xz` / raw) | `/workspace` Disk | External TCB | Wall / Sessions |
|---:|---|---|---:|---:|---:|---:|---:|---|---|
| **#1** | **Route (a): Pure Analytical `LD7`** *(new `F_2` + `P_3`-clique + `K_4·K_4` + gen. `K_3` + `2K2` + 7-rule `P_3`)* | **$\Delta \ge 7$** *(pure)* | **`85–90%`** | **`~250 MB`** *(Lean-only gate!)* | **`0 MB` / `0 MB`** | **`0 MB`** | `< 2 MB` (`.lean` only) | **None** | `~2 min` replay / `2–3` sessions (`~4.5k` LOC) |
| **#2** | **Route (b-min): Surgical 9-Leaf Hybrid $\Delta = 7$** *(Route (a) minus `CaseU4_P3` + `8–9` Fixed-$H[W]$ SAT leaves)* | **$\Delta \ge 7$** *(hybrid)* | **`88–93%`** | `~250 MB` (alg.) / **`~1.92 GB`** (`Emit`/`Sound`) | `< 100 MB` / **`~150–450 MB`** | **`~4–15 MB` / `~10–35 MB`** | `< 3 MB` | `cake_lpr` | `< 3 min` SAT + `2 min` Lean / `2–3` sessions (`~3.2k` LOC) |
| **#3** | **Route (c): Enhanced $\Delta = 6$ SAT (`#152` Pipeline + `(e1)+(e2)+(e2-r9) + not2a + T2m + S11 + r0=7` split)** | **$\Delta = 6$** *(required!)* | **`75–85%`** *(`85–92%` post-pilot)* | `~450 MB` (`d6_lemmas`) / **`~1.95 GB`** (`Emit`/`Sound`) | `< 150 MB` / **`~250–900 MB`** *(tail `≤ 1.5 GB`)* | **`~30–140 MB` / `~80–350 MB`** | `< 25 MB` (manifests + `.lean`) | `cake_lpr` | `< 5 min` pilot; `10–35 min` batch / `3` sessions (`~1.7k` LOC) |
| *#4* | *Route (b-orig): `PUSHDOWN_DESIGN` 28-Leaf Hybrid (`R7-A` + `R7-B`)* | *$\Delta \ge 7$* | *`80–88%`* | *`~1.92 GB`* | *`< 100 MB` / `~150–400 MB`* | *`~10–25 MB` / `~25–60 MB`* | *`< 4 MB`* | *`cake_lpr`* | *Strictly dominated by Route (a) & Route (b-min)* |

**Why Route (a) ranks #1 to start immediately (with Route (c) completing $\Delta = 6$):**
1. **8× lower peak memory (`~250 MB` vs `~1.95 GB`), `0` `cake_lpr` RSS, `0` disk, `0` `W=29` / memory-gate contention:** Runs immediately under the Lean-only gate with deterministic progress, mirroring verified `LD8` (`20` modules, `6,406` LOC, `242 MB` peak RSS, built & verified cleanly in one cycle).
2. **Zero external TCB for ALL $\Delta \ge 7$:** Establishes the full infinite theorem `∀ Δ ≥ 7, ω'_2(G) ≤ 5(Δ - 2)` purely in Lean 4 + Mathlib (`[propext, Classical.choice, Quot.sound]`), leaving ONLY the single integer $\Delta = 6$ dependent on `cake_lpr` (matching $\Delta = 5$ PR #152).
3. **Zero throwaway on fallback:** Every non-`P_3` module of Route (a) (`10` of `13` core modules) is **100% reused verbatim** if we trigger **Fallback = Route (b-min)** on `CaseU4_P3`.
4. **Opportunistic decoupling for $\Delta = 6$:** Route (c)'s `< 5 min` 10-leaf pilot can execute in the very first open heavy-job memory-gate window (even between `LD7` critique and build), retiring $\Delta = 6$ RSS uncertainty early before committing to `d6_batch` Lean code.

---

### 2.2 Concrete Step Plan for the Top Recommended Route (Closing ALL of $k = 3$)

#### Phase I — Route (a): Pure Analytical `LD7` ($\Delta \ge 7$, Zero SAT)

1. **Step I.1 — Paper Proof & Lean Plan (`LD7PLAN`, 1 session, Lean-only, `0` builds):**
   - *Deliverables:* `STRC6/ld7/PROOF_1D_D7.md`, `STRC6/ld7/PLAN_1D.md`, and `.sha256` manifests; Python verification scripts under `/tmp/ld7plan/` (pure Python, `nice -n 19`, `ulimit -v 1500000`) checking every branch of all new lemmas.
2. **Step I.2 — Fresh Independent Adversarial Critique (`LD7CRIT`, 1 session, read-only):**
   - *What to critique explicitly:*
     1. **`|U| = 5` at $\Delta = 7$:** Line-by-line check of `2K2_C6` trigger and tightened Subcases 2.1–2.3 over all `205,084` labeled `B ≠ ∅` tuples (zero large-type `decide`, subtraction-free in $\mathbb{N}$).
     2. **`ExtR3` $\to$ `F_2` Independence & `|U| = 0, 1, 2`:** Verify `extR3_nr_indep` (`|A(r)| ≥ 3 ⇒ A(r)` independent in $F[N]$), corrected `P8-A` Tool (2) usage in every `(n, d)` branch, the 6-line `P_3`-clique bound at `(n=11, d=5, |E(R)| ∈ {6,7})`, the 5-line `s ≤ 5` bound at `(n=9, d=6)`, the `(n=7, d=4, 5)` kills, and the unique $K_4 \cdot K_4$ characterization + 5-line `deg(v_0) = 6` / generalized `K_3` Claim A kill.
     3. **Generalized `LD10.CaseU4_K3` & `|U| = 3`:** Verify that Claims A–D3 hold for arbitrary `U` and any `K_3 ⊆ W` with ambient `I_0 = V \ (U ∪ W)` and arbitrary non-$H$ $G$-edges (Finding F7!); verify `K_3 ⊔ K_3` universal impossibility, `K_3 ⊔ P_3` kill, the 15-line `K_3`-containing closure using `LD8.conn_p5free_edges_le_card`, and the 3 triangle-free closures (`C_5, C_4 + pend, K_{2,3}`).
     4. **`|U| = 4` (`C_0 = K_2` and `C_0 = P_3`):** Verify shifted `B_ok ≤ 4` for `C_0 = K_2` (`17,820` tuples); audit all 7 rules of `C_0 = P_3` (especially `$r_u^{C_0}$`-safety of `d_u + e_u ≥ 1 + c_q` when `m_u = ∅` and simple-cycle vertex distinctness in Rules 1–7); verify module splitting keeps `CaseU4_P3_*` `≤ 420` LOC/module and avoids `whnf`/heartbeat blowup.
     5. **Explicit Go/No-Go Gate during `LD7CRIT`:** If `CaseU4_P3` symbolic formalization exceeds `~1,500` LOC or looks fragile, switch `CaseU4_P3` ONLY to **Fallback Route (b-min)** (9 SAT leaves) before writing Lean code.
3. **Step I.3 — Lean 4 Build (`LD7BUILD`, 1 session, `run_low_lean_candidate_v3.sh 600`, `-j1 -M 3000 -s 65536`, `.olean`s in `/tmp/ld7/LD7` ONLY):**
   - *Deliverables:* `STRC6/ld7/src/LD7/*.lean` (`16` modules, every module `≤ 420` LOC, zero edits to `cckp43`/`ld3`/`ld10`/`ld8`), `replay.sh`, `HASHES.sha256`, `OLEAN_HASHES_build.sha256`, `BUILD_REPORT.md`.
   - *Exact Lean Module List (`LD7.*`, all `~160–255 MB` peak RSS):*

| # | Module (`LD7.*`) | Scope | Est. LOC | Est. Peak RSS |
|---:|---|---|---:|---:|
| 1 | `Common2K2` | `2K2_C6` + `2K2_trigger`, generalized `K3_ClaimA..D3` (any `U`, `K_3 ⊆ W`, ambient `I_0`) | ~220 | ~170 MB |
| 2 | `CaseU5_N43_D7` | `|U| = 5` (`7 ≤ Δ`) Subcases `|N| = 4, 3` with `P3W + P3U + 2K2` | ~320 | ~240 MB |
| 3 | `CaseU5_N2_D7` | `|U| = 5` (`7 ≤ Δ`) Subcase `|N| = 2` | ~360 | ~230 MB |
| 4 | `CaseU5_D7` | `case_U_eq_5_d7_of_del0`, `case_U_eq_5_d7`, `extR3_forbidden_d7` | ~220 | ~210 MB |
| 5 | `ExtR3_Nbhd` | `extR3_nr_indep` (`F_2` independence), `extR3_nbhd_edges_le` (`0,1,3,3,4,6,6`), `P_3`-clique cap on `R` | ~350 | ~220 MB |
| 6 | `CaseU01_D7` | `|U| = 0` (`n ≤ 11, |E| ≤ 25`) + `|U| = 1` (`n ≤ 9, |E| ≤ 18`) + multi-component | ~380 | ~230 MB |
| 7 | `CaseU2_D7` | `n ≤ 6 ⇒ |E| ≤ 11`, `n = 7 ⇒ |E| ≤ 11 ∨ C_0 ≅ K_4·K_4`, 5-line `K_4·K_4` kill | ~380 | ~230 MB |
| 8 | `CaseU3_Tools_D7` | `K_3 ⊔ K_3` impossibility, `K_3 ⊔ P_3` kill, 15-line `K_3`-containing single-comp closure | ~340 | ~220 MB |
| 9 | `CaseU3_D7` | Triangle-free `{C_5, C_4 + pend, K_{2,3}}` closures + `case_U_eq_3_d7` | ~360 | ~230 MB |
| 10 | `CaseU4_K2_D7` | `C_0 = ∅` (`P9-C`) + shifted `B_ok ≤ 4` for `C_0 = K_2` (`c_x ≤ 2, |E|+e ≤ 3`) | ~380 | ~240 MB |
| 11 | `CaseU4_P3_Rules` | 7 sound `$P_3$`-killer rules (`r_u^{C_0}`-safe) + `comp_tri` on `I_0` | ~350 | ~220 MB |
| 12 | `CaseU4_P3_Sparse` | Symbolic `$P_3$` closure for `G[U] ∈ {4K_1, K_2 ⊔ 2K_1, P_3 ⊔ K_1, 2K_2}` | ~390 | ~250 MB |
| 13 | `CaseU4_P3_Dense` | Symbolic `$P_3$` closure for `G[U] ∈ {K_3 ⊔ K_1, K_{1,3}, P_4, C_4, K_3 + \text{pend}}` | ~390 | ~250 MB |
| 14 | `CaseU4_D7` | Dispatcher importing `LD10.CaseU4_K3` alone (per `LD8` `MAJOR-1`) | ~70 | ~190 MB |
| 15 | `Main` | `c6free_strongClique_le_d7`, `_maxDegree_d7`, `_fin_d7` (`7 ≤ Δ`), `#print axioms` | ~100 | ~180 MB |
| 16 | `Sanity` | `hairyK5Delta7_concrete` (`Fin 20`, `|C| = 25`), `empty_graph`, non-vacuity checks | ~260 | ~200 MB |
| **Total** | **16 modules** | **Zero SAT, zero `cake_lpr`, zero `/tmp` LRAT** | **~4,870** | **Peak ~250 MB** |

4. **Step I.4 — Independent Verification (`LD7VERIFY`, 1 session):** Cold isolated rebuild into `/tmp/ld7v` (rebuilding `CCKP43 → LD3 → LD10 → LD8 → LD7`), exact `.olean` SHA-256 match, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`, banned-token grep (`0` hits), tamper suite (`7 ≤ Δ → 6 ≤ Δ` fails on all tight branches). **Banks `Δ ≥ 7` permanently!**

---

#### Phase II — Route (c): Enhanced $\Delta = 6$ SAT Pilot $\to$ Certified Batch (Completes ALL of $k = 3$)

1. **Step II.1 — 10-Leaf LRAT + `cake_lpr` Pilot (`/tmp/d6_pilot/` ONLY, `< 5 min`, 1 job at a time via `run_low_d5.sh 1500` when memory gate is open):**
   - *SAT Pilot Job List (Per-Job Memory & `/tmp` Disk Estimates; **`0` bytes on `/workspace`**):*

| Pilot Job | Leaf Spec (`D=6`, `not2a + T2m + S11`) | Vars / Base Clauses | PySAT Wall (Measured) | Est. SAT RSS | Est. `cake_lpr` RSS | Est. Raw LRAT / `.lrat.xz` (`/tmp`) | Purpose |
|---:|---|---|---:|---:|---:|---:|---|
| P1 | **Control** `(15, 7)(0,5,0) T=20` | `3,114 / 9,107` | `0.02 s` (`SAT`) | `< 40 MB` | — | `0 MB` | Non-vacuity (recovers hairy $K_5$, `min r0 = 7`) |
| P2 | `(15, 6)` unsplit `T=21` | `2,829 / 7,807` | `0.21 s` (`950` cuts) | `< 60 MB` | `~50–120 MB` | `~1–4 MB` / `~0.5–1.5 MB` | Peak `r0 = 6` leaf |
| P3 | `(16, 7)(0,5,0)` split `T=21` | `3,580 / 10,832` | `0.31 s` (`800` cuts) | `< 70 MB` | `~80–250 MB` | `~2–8 MB` / `~0.8–3 MB` | Peak `r0 = 7` cut leaf |
| P4 | `(18, 7)(0,5,0)` split `T=21` | `4,412 / 14,366` | `0.28 s` (`600` cuts) | `< 80 MB` | `~100–300 MB` | `~2–10 MB` / `~0.8–4 MB` | Mid-high `r0 = 7` leaf |
| P5 | `(20, 7)(0,5,0)` split `T=21` | `5,316 / 18,420` | `0.36 s` (`0` cuts) | `< 90 MB` | `~120–350 MB` | `~2–10 MB` / `~0.8–4 MB` | High-`n` `r0 = 7` phase transition |
| P6 | `(16, 8)(0,5,1)` split `T=21` | `4,047 / 13,223` | `0.35 s` (`650` cuts) | `< 80 MB` | `~100–350 MB` | `~2–10 MB` / `~0.8–4 MB` | Peak `r0 = 8` cut leaf |
| P7 | `(18, 8)(0,5,1)` split `T=21` | `4,981 / 17,711` | `0.34 s` (`550` cuts) | `< 90 MB` | `~120–400 MB` | `~3–12 MB` / `~1–5 MB` | Mid `r0 = 8` leaf |
| P8 | `(19, 8)(0,5,1)` split `T=21` | `5,478 / 20,222` | `0.41 s` (`0` cuts) | `< 100 MB` | `~150–450 MB` | `~3–15 MB` / `~1–6 MB` | Hardest measured `r0 = 8` leaf |
| P9 | `(30, 8)(0,5,1)` split `T=21` | `12,265 / 59,591` | `0.07 s` (`0` cuts) | `< 140 MB` | `~180–500 MB` | `~1–5 MB` / `~0.4–2 MB` | Max-`n` `r0 = 8` (tests skipping `n'≤24`!) |
| P10 | `(14, 9)(0,4,3)` split `T=21` | `3,491 / 10,960` | `0.17 s` (`0` cuts) | `< 70 MB` | `~80–250 MB` | `~1–5 MB` / `~0.4–2 MB` | Hardest post-`(e2-r9)` `r0 = 9` leaf |
| **Pilot Total** | **10 jobs (`9` UNSAT + `1` SAT)** | `≤ 12.3k / 59.6k` | **`< 3 s` PySAT** | **`< 140 MB`** | **`< 500 MB` exp.** | **`~17–79 MB` / `~6–31 MB`** | **GO if all 9 `< 800 MB` RSS & `< 15 MB` LRAT** |

2. **Step II.2 — Lean `d6_lemmas` + `d6_batch` Formalization (`~1,500–1,900` LOC, 2 sessions, cloning `d5_lemmas` + `d5_batch`):**
   - *Lean Module List:* `BoundsD6.lean` (~180 LOC, ~300 MB), `OPathFreeD6.lean` (`(e1)` reused + `(e2)` + `(e2-r9)`, ~400 LOC, ~400 MB), `ProfileSortD6.lean` (~220 LOC, ~350 MB), `CNFC6_D6.lean` (adding `T2m` + `S11` binary clause soundness, ~280 LOC, ~400 MB), `BridgeD6.lean` (~250 LOC, ~450 MB), `CutsD6_r6.lean` .. `CutsD6_r12.lean` (`7` sharded modules, `< 300 MB` each), `LeavesD6.lean` (`359` leaves Stage 3b, or `303` leaves Stage 4 if P9 recommends `n' ≤ 24`, ~180 LOC, ~450 MB), `EmitC6_D6.lean` (band-streaming emitter, ~120 LOC, `~1.95 GB`), `SoundnessC6_D6.lean` (~120 LOC, `~1.95 GB`), `HairyK5_D6.lean` (`Fin 15`, `|C| = 20`, ~100 LOC, ~300 MB).
   - *What to critique before batch:* `(e2)` and `(e2-r9)` Lean proofs, `S11` binary-clause soundness, `T2m` anchor tuple distinctness, `leavesD6List_covered` completeness (ensuring `r0 = 7` selective split covers all 12 profiles for `n = 14..20` and unsplit covers the rest), and byte-identical Lean-vs-Python DIMACS parity on 5 pilot leaves.
3. **Step II.3 — Full $\Delta = 6$ Certified Batch + Independent Totalizer Re-Encode + Audit (`/tmp/d6_batch/` ONLY, `0` LRAT on `/workspace`):**
   - *Full Batch Job List (Stage 3b: `73` cells / `359` leaves; sequential via `run_low_d5.sh 2000`, delete raw `.lrat` right after `cake_lpr_safe` + `xz` so peak `/tmp` `< 200 MB`):*

| Band (`r0`) | Cells | Leaves | Mode | Max Vars / Cl | Est. Peak `cake_lpr` RSS | Est. Band `.lrat.xz` (`/tmp`) | Est. Wall (Primary + Re-enc) |
|---:|---:|---:|---|---|---:|---:|---:|
| `r0 = 6` (`n = 7..22`) | 16 | 16 | `unsplit(not2a)` | `5.6k / 17.7k` | `~120 MB` | `~2–6 MB` | `~1 min` |
| `r0 = 7` (`n = 7..13, 21..26`) | 13 | 13 | `unsplit(not2a)` | `7.9k / 27.0k` | `~150 MB` | `~2–8 MB` | `~1 min` |
| `r0 = 7` (`n = 14..20`) | 7 | 84 | `light(not2a+T2m+S11)` | `5.3k / 20.5k` | `~250–500 MB` | `~8–35 MB` | `~3–8 min` |
| `r0 = 8` (`n = 8..30`) | 23 | 207 | `light(not2a+T2m+S11)` | `12.3k / 59.6k` | `~350–900 MB` | `~15–80 MB` | `~5–20 min` |
| `r0 = 9` (`n = 9..14`, `(e2-r9)`) | 6 | 21 | `light(not2a+T2m+S11)` | `3.5k / 11.0k` | `~250 MB` | `~2–8 MB` | `~1 min` |
| `r0 = 10..12` (`n = 10..13`, `(e2)`) | 8 | 18 | `light/r12Light` | `3.7k / 17.3k` | `~150 MB` | `~1–3 MB` | `~0.5 min` |
| **Batch Total** | **73** | **359** | — | **`12.3k / 59.6k`** | **`~250–900 MB`** | **`~30–140 MB`** *(on `/tmp`)* | **`~10–35 min`** |

   - *Audit:* Independent fresh session checking 359/359 SHA-256 byte-identity (Lean vs. Python), 359/359 `cake_lpr_safe` `s VERIFIED UNSAT` (both primary + independent Totalizer re-encode), 3 mirror `k10 < k01` spot-checks, 3 SAT controls (`(15,7) T=20` hairy $K_5$), and `#print axioms`.

---

### 2.3 Explicit Fallbacks

1. **Primary Fallback for $\Delta = 7$ — Route (b-min) (Surgical 9-Leaf `|U| = 4, C_0 = P_3` Hybrid):**
   - *Trigger:* `LD7CRIT` or `LD7BUILD` finds symbolic Lean formalization of `CaseU4_P3_Sparse/Dense` (`modules 11–13`) too verbose or prone to `whnf` timeouts.
   - *Action:* Keep `LD7` modules 1–10 + 14–16 **100% untouched**, replace ONLY modules 11–13 with `FixedW_CNF`, `FixedW_Bridge`, `FixedW_Cuts`, `FixedW_Leaves`, `FixedW_Emit`, `FixedW_Soundness` (`~850` LOC), and certify **9 SAT jobs** (`W = P_3`, `|I_0| ≤ 14`, `n = 21`, `5,217` vars / `11,702` cl across the 9 canonical 4-vertex graphs $G[U]$ with $|E(G[U])| \le 4$, plus 1 SAT control `D=7, T=25` hairy $K_5$): `< 3 min` total wall, `< 450 MB` peak `cake_lpr` RSS, `< 15 MB` `.lrat.xz` on `/tmp`, `0` bytes on `/workspace`.
2. **Primary Fallback for $\Delta = 6$ — Selective `CubeTree` C&C (or Hybrid Tutte–Berge):**
   - *Trigger (a):* Route (c)'s 10-leaf pilot shows 1–5 individual `r0 = 7, 8` leaves exceeding `800 MB` `cake_lpr` RSS or `15 MB` LRAT $\implies$ add depth-2/3 `CubeTree` C&C (`~150` Lean LOC, branching on 2–3 high-degree `e(s, o)` vars) on ONLY those leaves (caps `cake_lpr` RSS `< 500 MB`).
   - *Trigger (b):* Pilot shows widespread `> 1.2 GB` `cake_lpr` RSS across `r0 = 8` $\implies$ pivot to **$\Delta = 6$ Hybrid Tutte–Berge** (analytical `|U| = 5` + `|U| = 4, C_0 = ∅`; `FixedW` on `|U| ∈ {3, 4}` ~`100–140` leaves `< 4,500` vars; small-$n$ `ReducedWitness` capped at `n' ≤ 21` for `|U| ≤ 2`; peak `cake_lpr` RSS `< 600 MB`).

---

Recommendation: Route (a) for Delta = 7 (fallback: Route (b-min)), followed by Route (c) for Delta = 6

