# Adversarial Critique: Target Theorem 1B ($\Delta \ge 10$) Proof & `LD10` Lean 4 Plan

- **Date:** 2026-11-29 (PST)
- **Reviewer:** Fresh, independent, adversarial critique session (`LD10CRIT`; read-only outside `STRC6/ld10/CRITIQUE_1B.md(+.sha256)` and `/tmp/ld10crit/`; zero Lean runs, zero SAT solvers, zero installs/git/web/sends).
- **Inputs Audited:**
  - Human proof: [PROOF_1B_D10.md](file:///workspace/research/STRC6/ld10/PROOF_1B_D10.md) (`sha256sum -c PROOF_1B_D10.md.sha256`: `OK`)
  - Lean 4 plan: [PLAN_1B.md](file:///workspace/research/STRC6/ld10/PLAN_1B.md) (`sha256sum -c PLAN_1B.md.sha256`: `OK`)
  - Read-only verified baselines: `STRC6/ld3/src/LD3/*.lean` (`10/10 OK`), `STRC6/ld3/PROOF_1A.md`, `STRC6/cckp43/src/CCKP43/*.lean` (`8/8 OK`), pinned Mathlib `/workspace/conjectures/formal-conjectures/.lake/packages/mathlib`.
  - Background: [PUSHDOWN_DESIGN.md](file:///workspace/research/STRC6/d6/PUSHDOWN_DESIGN.md), [PDREV.md](file:///workspace/research/STRC6/d6/PDREV.md), `STRC6/d6/pdrev_scripts/`.

---

## Executive Summary

1. **Human Proof (`PROOF_1B_D10.md`) — 100% SOUND (0 BLOCKING, 0 MAJOR, 1 MINOR prose clarification):** Every new step (Lemma B1, Lemma P10-B / Lemmas B2–B6 + Theorem B7, Theorem B8, Lemma P10-A / Lemmas B9–B10, Theorem B11) and every $\Delta \ge 11$ occurrence in `PROOF_1A.md` / `LD3/*.lean` was audited line by line, including at $\Delta = 10$ exactly, and stress-tested by four independent pure-Python exact brute-force scripts under `/tmp/ld10crit/` (zero SAT). All finite claims, edge partitions, 6-cycle distinctness checks, non-$H$ $G$-edge interactions, and subtraction-free $\mathbb{N}$-bounds pass with **0 failures**.
2. **Sharpness at $\Delta = 10$ — VERIFIED:** Hairy $K_5$ (`hairyK5Delta 10`, $|V| = 35$, $5$ core vertices + $30$ pendant leaves) has exact $\Delta = 10$, is exhaustively $C_6$-free, and has a strong clique of size $40 = 5(10) - 10$ verified by exact line-graph BFS ($\operatorname{dist}_{L(G)} \le 2$ across all $40 \times 40$ edge pairs).
3. **Lean 4 Plan (`PLAN_1B.md`) — SOUND CORE, 2 MAJOR + 3 MINOR FIXES NEEDED BEFORE BUILD:**
   - Every single cited Mathlib (`23/23`), `LD3` (`24/24`), and `CCKP43` (`4/4`) declaration exists at the exact cited `file:line` with exact compatible types; `LD3` is strictly read-only; imports are targeted (zero `Mathlib.Tactic.*`, zero `interval_cases`, zero `import Mathlib`); `LD10/Main.lean` replicates `LD3/Main.lean`'s pure-Mathlib `DecidableRel` isolation faithfully.
   - **Two concrete MAJOR plan issues** were caught that should be fixed before starting the Lean build:
     - **`MAJOR-1` (`LD10/Sanity.lean` S4 instance diamond):** Declaring default-priority `instance instDecidableRelK3WitnessAdj : DecidableRel k3Witness.Adj` right before calling `Classical`-elaborated `LD10.case_U_eq_4_k3_killer` creates a `DecidableRel`/`Fintype` mismatch on `hdeg` (plus a `DecidableEq (Fin 7)` vs. `Classical.decEq (Fin 7)` non-definitional equality on `hC₀ : C₀ = {4, 5, 6}`).
     - **`MAJOR-2` (`LD10/CaseU5_Algebra_D10.lean` size & memory headroom):** Forking `LD3/CaseU5_Algebra.lean` (already `579 LOC / 257 MB` peak — just `3 MB` below the `260 MB` ceiling) and adding `+25–35 LOC` estimates `590–615 LOC / 250–260 MB`, risking breaching both `<= ~600 LOC` and `<= ~260 MB`. Risk R1's 1-step split (`CaseU5_SumBound.lean` + `CaseU5_Algebra_D10.lean`) should be promoted to the **primary** layout upfront.

---

## 1. Line-by-Line Mathematical Audit of `PROOF_1B_D10.md` & All $\Delta \ge 11$ Sites in `PROOF_1A.md`

### 1.1 Exhaustive Audit of Every $\Delta \ge 11$ Site in `PROOF_1A.md` and `LD3/*.lean`

We ran `rg -n "11"` across [PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md) and all 10 verified modules in `STRC6/ld3/src/LD3/*.lean` and checked every single mathematical inequality against $\Delta = 10$ directly:

| `PROOF_1A.md` Section & Lines | Verified `LD3` Declaration (`file:line`) | Sharpest Valid $\Delta$ | Exact Check at $\Delta = 10$ | Status |
|---|---|---|---|---|
| §1.2–1.3 (`L56–73`) | `LD3/Main.lean:53`, `LD3/Sanity.lean:53` | $\Delta \ge 5$ (sharpness), $\Delta \ge 2$ ($5\Delta \ge 10$) | $5(10) - 10 = 40$, zero $\mathbb{N}$-truncation | Valid verbatim |
| §2 Lemma 2.1 (`L79–82`) | `LD3.matchingNumber_le_five` (`Defs.lean:146`) | $\Delta$-free | $\mu(H) \le 5$ | Valid verbatim |
| §3 Prop. 3.1 – Cor. 3.4 (`L96–162`) | `LD3.tutte_berge_exists` (`TutteBerge.lean:265`) | $\Delta$-free | $\|U\| + \sum t_C = \mu(H) \le 5$ | Valid verbatim |
| §4 Lemmas 4.1–4.3, Prop. 4.4 (`L172–221`) | `LD3/CommonC6.lean:17, 46, 124, 248` | $\Delta$-free | Note: `step5_bipartite_C6_common_nbrs` (`L124`) requires only `Disjoint U I₀` | Valid verbatim |
| §5 Thm. 5.5 (`L231–305`) | `LD3.case_U_le_3` (`KST.lean:242`, **already `10 ≤ Δ`**) | **$\Delta \ge 10$** | $\|U\|=0$: $36 \le 40$; $\|U\|=1$: $36 \le 40$; $\|U\|=2$: $37 \le 40$; $\|U\|=3$: $40 \le 40$ (tight) | Valid verbatim |
| §6.1 Subcase 4.0 (`L315–319`) | `LD3.delGraph_edges_zero_of_compHalfSum_zero` (`TutteBergeEasy.lean:279`) | **$\Delta \ge 10$** | $4(10) = 40 \le 40$ (tight) | Valid verbatim |
| §6.2 Lemma 6.1(1)–(2) (`L327–352`) | `LD3.k3_u4_accounting` (`CaseU4.lean:124`) | $\Delta$-free | Exact $r_x^{C_0}$-safe identities | Valid verbatim |
| **§6.2 Lemma 6.1(3) (`L338, 353–355`)** | **`LD3/CaseU4.lean:356–358`** | **$\Delta \ge 11$ (BARRIER #1)** | At $\Delta = 10$ with $\|E(H[C_0])\| = 3$, budget $\le 12 - 10 = 2$ allows $\|E(G[U])\| + e = 2$ | **Closed by P10-B (`CaseU4_K3` + `CaseU4_D10`)** |
| §6.2 Lemma 6.2 (`L357–365`) | `LD3.u4_triple_inter_bound` (`CaseU4.lean:271`) | $\Delta$-free | Triple-intersection bound on $I_0$ | Valid verbatim |
| §6.2 Thm. 6.3 Subcases 4.1A/B (`L372–380`) | `LD3/CaseU4.lean:359–574` | 4.1A: $\Delta \ge 8$; **4.1B: $\Delta \ge 10$** | 4.1A: $\|Y\| \ge 10 - 5 = 5 \ge 3$; 4.1B: $\|Y\| \ge 10 - 7 = 3 \ge 3$ (tight) | Valid verbatim once budget $\le 1$ |
| §7.1 Lemma 7.1 (`L392–411`) | `LD3.step4_u5_accounting` (`CaseU5_Accounting.lean:57`) | $\Delta$-free (in Lean; $5\Delta \ge 10$ for $\Delta \ge 2$) | Exact $\|U\| = 5$ accounting | Valid verbatim |
| §7.2 Lemma 7.2 (`L415–426`) | `LD3.case_U5_compl_maxdeg_le_one` (`CaseU5_Accounting.lean:208`, **already `6 ≤ Δ`**) | $\Delta \ge 6$ | $\|S_u \cap S_v\| \ge 10 - 5 = 5 \ge 1$ | Valid verbatim |
| §7.3 Lemma 7.3 (`L432–445`) | `LD3.u5_p3weak_trigger` (`CaseU5_Accounting.lean:415`, **already `7 ≤ Δ`**) | $\Delta \ge 7$ + $M_a + M_b + 3 \le \Delta + d_c$ | At $\Delta = 10$, needs $M_a + M_b \le d_c + 7$ | Valid verbatim once P10-A holds |
| **§7.3 Lemma 7.4 & Thm. 7.5 (`L447–511`)** | **`LD3/CaseU5_Algebra.lean:74–578`** | **$\Delta \ge 11$ (BARRIER #2)** | Line 500 (`|B| ≥ 2, |N| = 2, f(a) < f(c) ≤ f(b)`) lost $+1$, giving $\le d_c + 8$ | **Closed by P10-A (`CaseU5_Algebra_D10`)** |

**Result:** No hidden $\Delta \ge 11$ dependencies exist anywhere in `PROOF_1A.md` or `LD3/*.lean`.

### 1.2 Line-by-Line Verification of New Steps (Lemmas B1–B10, Theorems B7, B8, B11)

- **Lemma B1 (`exists_unique_comp_k3_or_le_two`, `PROOF_1B_D10.md:85–94`):**
  - Step 1 calls verified `LD3.exists_unique_comp_of_compHalfSum_one` (`CaseU4.lean:33–120`).
  - Step 2 embeds $E(H[C_0])$ injectively into $E(H - U)$ via $\mathrm{Sym2.map}\;\iota$ (using $U \cap C_0 = \emptyset$); finite subset-cardinality equality (`Finset.eq_of_subset_of_card_le`) recovers $E(H - U) = E(H[C_0])$, i.e., $x, y \notin U \land xy \in E(H) \implies x, y \in C_0$. Verified sound without editing `LD3`.
  - Step 3: $|E(H[C_0])| = 3 \implies 3 \le \binom{|C_0|}{2}$ with $|C_0| \le 3 \implies |C_0| = 3 \implies C_0 = \{p, q, r\}$ with $E(H[C_0]) \subseteq \{\{p,q\},\{q,r\},\{r,p\}\}$ (by looplessness) $\implies pq, qr, rp \in E(H)$. Sound.
- **Lemma B2 (Claim A, `L116–130`):** Under the $K_3$-hypothesis ($I_0 := V \setminus (U \cup C_0)$ ambient complement, arbitrary non-$H$ $G$-edges permitted), if $C_u = \emptyset$ then strong adjacency between $\{u, w\} \in S$ and every edge of $K_3 = H[C_0]$ forces $|N_G(w) \cap C_0| \ge 2$ for every $w \in N_u^0$. Choosing distinct $w_1, w_2 \in N_u^0$, $p' \in N_G(w_1) \cap C_0$, $q' \in (N_G(w_2) \cap C_0) \setminus \{p'\}$, and $r' \in C_0 \setminus \{p', q'\}$ yields simple $C_6 = (u, w_1, p', r', q', w_2, u)$ across disjoint $U, I_0, C_0$. All 6 vertices pairwise distinct, all 6 edges in $E(G)$. Sound.
- **Lemma B3 (Claim B, `L134–150`):** With $C_u = \{p\}$, strong adjacency between $\{u, w\}$ and $\{q, r\}$ forces $wq \in E(G) \lor wr \in E(G)$ for all $w \in N_u^0$. Distinct $w_1, w_2 \in N_u^0$ with $w_1 q, w_2 r \in E(G)$ form simple $C_6 = (u, w_1, q, p, r, w_2, u)$. Picking distinct $w_0, w_1 \in N_u^0$ forces uniformity of $q_u \in \{q, r\}$ for every $w \in N_u^0$, including $w_0$ itself (via $(w_1, w_0)$). Note: $w$ may or may not touch $p$ (irrelevant chord); Claim B only asserts $N_G(w) \cap \{q, r\} = \{q_u\}$. Sound.
- **Lemma B4 (Claim C, `L154–173`):** For distinct $u, v \in U_{\ge 2}$ with $uv \notin E(G)$, `LD3.step5_bipartite_C6_common_nbrs` on $I_0$ (which requires only $U \cap I_0 = \emptyset$, NOT $H$-independence of $I_0$ — see `MINOR-3`) gives $2 \le \min(|N_u^0|, |N_v^0|) \le |S_u^0 \cap S_v^0| + 1 \implies \exists x \in S_u^0 \cap S_v^0 \subseteq I_0$ (even if $x$ is isolated in $H$). By Claim A, $C_u, C_v \neq \emptyset$:
  - $|C_u \cup C_v| \ge 2$: pick distinct $p' \in C_u, q' \in C_v$ and third $r' \in C_0 \implies C_6 = (u, p', r', q', v, x, u)$ (6 distinct vertices, 6 $G$-edges).
  - $|C_u \cup C_v| = 1$: $C_u = C_v = \{p'\}$; Claim B on $v$ yields $q_v \in C_0 \setminus \{p'\}$ adjacent in $G$ to all of $N_v^0$; since $|N_v^0| \ge 2$, $|N_v^0 \setminus \{x\}| \ge 1$, giving $y \in N_v^0 \setminus \{x\}$ and $C_6 = (u, x, v, y, q_v, p', u)$ (6 distinct vertices across $U, I_0, C_0$, 6 $G$-edges). Sound.
- **Lemma B5 (Claim D1, `L177–194`):** If $C_{u_1} = C_{u_2} = \{p'\}$, Claim B yields $q_1, q_2 \in C_0 \setminus \{p'\}$; pick $x \in N_{u_1}^0$, $y \in N_{u_2}^0 \setminus \{x\}$. If $q_1 = q_2$: $C_6 = (u_1, p', u_2, y, q_1, x, u_1)$. If $q_1 \neq q_2$: Claim C gives $u_1 u_2 \in E(G)$ and $q_1 q_2 \in E(H)$, giving $C_6 = (u_1, x, q_1, q_2, y, u_2, u_1)$. Both have 6 distinct vertices and 6 $G$-edges. Sound.
- **Lemma B6 (Claims D2 & D3, `L198–211`):**
  - (D2) Three distinct $u_1, u_2, u_3 \in U_{\ge 2}$ + D1 ($p' \in C_{u_1}, q' \in C_{u_2}$ distinct) + $r' \in C_0 \setminus \{p', q'\}$ + Claim C ($u_2 u_3, u_3 u_1 \in E(G)$) form $C_6 = (u_1, p', r', q', u_2, u_3, u_1)$. Sound.
  - (D3) $|U_{\ge 2}| = 2$, $w \in U \setminus U_{\ge 2}$ with $|N_G(w) \cap C_0| = 3 \implies N_G(w) \cap C_0 = C_0$; with D1 ($p', q'$) + $r'$ + Claim C ($u_1 u_2$), forms $C_6 = (u_1, u_2, q', w, r', p', u_1)$. Sound.
- **Theorem B7 (Lemma P10-B, `L217–255`):** Using $V = U_{\ge 2} \sqcup W \sqcup C_0 \sqcup I_0$ and explicit `hdel_mem` ($E(H - U) = E(H[C_0])$), $E(H)$ is covered by 5 pairwise disjoint sets $E_1, \dots, E_5$ with $|E_1| \le |U_{\ge 2}|\Delta$, $|E_2| \le \binom{|W|}{2}$ (**counted once, NOT double-counted**), $|E_3| \le \sum_{w \in W} |N_H(w) \cap C_0|$ ($\le 2|W|$ when $|U_{\ge 2}| = 2$ by D3, else $\le 3|W|$), $|E_4| \le |W|$, $|E_5| \le 3$. All three $|U_{\ge 2}| \in \{2, 1, 0\}$ cases give $2\Delta + 10$, $\Delta + 18$, $25$, each $\le 5\Delta - 10$ for all $\Delta \ge 7$ (tight at $\Delta = 7$: $25 = 25$ and $7 + 18 = 25$; fails at $\Delta = 6$: $22 > 20$). Sound.
- **Theorem B8 (`case_U_eq_4_d10`, `L261–282`):** Subcase 4.0 gives $4\Delta \le 5\Delta - 10$ ($\Delta \ge 10$). Subcase 4.1 applies Lemma B1: $K_3$ closes via Theorem B7 ($\Delta \ge 10 \ge 7$); $|E(H[C_0])| \le 2$ with $5\Delta \le |S| + 9$ and `LD3.k3_u4_accounting` forces $\Delta + |E(G[U])| + m_{\mathrm{ex}} + e \le 11 \implies |E(G[U])| + e \le 1$ at $\Delta \ge 10$, after which Subcase 4.1A ($|Y| \ge \Delta - 5 \ge 5 \ge 3$) and Subcase 4.1B ($|Y| \ge \Delta - 7 \ge 3$) close verbatim via `LD3.u4_triple_inter_bound` and `LD3.K33_contains_C6`. Sound.
- **Lemma B9 (P10-A Part (a), `L296–318`):** Expanding $\mathrm{nec}(U, U)$ and $\mathrm{nec}(N, U)$ across $U = \{c\} \sqcup N \sqcup R$ ($|R| = 4 - |N|$) gives the exact additive identity $2m_G + \mathrm{nec}(N, N) = 2\sum_{x \in N} \bar{d}_x + \mathrm{nec}(R, R)$. Using $\mathrm{nec}(R, R) \le |R|(|R|-1) = 2\binom{4-|N|}{2}$, $\sum_{x \in N} (d_x + \bar{d}_x) = 4|N|$, and $2\sum_{x \in N} e_x + 2e_c + 2 \le 2m_G$, canceling $2m_G$ yields $2\sum_{x \in N} f(x) + 2e_c + \mathrm{nec}(N, N) + 2 \le 8|N| + 2\binom{4 - |N|}{2}$ (valid for all $c \in U$, division-free in $\mathbb{N}$). Sound.
- **Lemma B10 (P10-A Part (b), `L324–381`) & Theorem B11 (`case_U_eq_5_d10`, `L387–400`):**
  - Case 1 ($|B| = 1$): all three $|N| \in \{2, 3, 4\}$ give $M_a + M_b \le 8, 7, 7 \le d_c + 7$ ($9, 8, 7$).
  - Case 2 ($|B| \ge 2$): $m_G \le 2|B|$ gives $e_c \le 1$. At $|N| = 3, 4$, bounds give $\le 7, 7 \le 8, 7$. At the critical $|N| = 2$ ($d_c = 2$, need $\le 9$):
    - $f(a) \ge 1 \implies f(b) + e_c \le 7 \implies$ all 3 orderings $\le 8, 9, 6 \le 9$;
    - $f(a) = 0 \implies d_a = e_a = 0 \implies \bar{d}_a = 4 \ge 2 \implies a \in B \implies e_c \le e_a = 0 \implies e_c = 0$, $f(c) = 2$; also $d_a = 0, b \in N \subseteq U \implies ab \notin E(G) \implies \mathrm{nec}(N, N) \ge 2 \implies 2f(b) + 2 \le 16 \implies f(b) \le 7 \implies M_a + M_b = 2 + \max(2, f(b)) \le 9$.
  - Theorem B11: at $\Delta \ge 10$, $B = \emptyset$ closes via `LD3.case_U5_compl_maxdeg_le_one` ($\Delta \ge 6$); $B \neq \emptyset$ gives $M_a + M_b + 3 \le d_c + 10 \le \Delta + d_c$ and $\Delta \ge 7$, firing `LD3.u5_p3weak_trigger` verbatim. Sound.

---

## 2. Independent Exact Pure-Python Brute-Force Verification (`/tmp/ld10crit/`)

All scripts ran under `ulimit -v 1200000` and `nice -n 19` in pure Python (**zero SAT solvers**, `< 30 s` each):

| Script (`/tmp/ld10crit/`) | Exact Exhaustive Scope | Result |
|---|---|---|
| `test_p10a_u5.py` | All $2^{10} = 1{,}024$ labeled 5-vertex graphs $G[U]$; all $205{,}184$ $(G[U], e)$ tuples ($B = \emptyset$: `100`, $\|B\| = 1$: `1,510`, $\|B\| \ge 2$: `203,574`); all `1,025,920` $(G[U], e, c)$ Lemma B9 checks; all min-$e_c$ choices and all tie-breaking $(a, b)$ pairs; Case 7A Ham-$P_5$ and Lemma 7.3 at $\Delta = 10$ | **PASS (`0` violations):** Lemma B9 `max(LHS - RHS) = 0`; global `max(M_a + M_b - d_c) = 7` (by branch: `B=1: 6, 6, 7`; `B>=2: 7, 6, 6`); Subcase 2b (`f(a)=0`) hit `34,500` times (`240` tight at `7`), every hit satisfies $d_a = e_a = e_c = 0$, $\mathrm{nec}(N,N) \ge 2$, $f(b) \le 7$. |
| `test_p10b_u4.py` | Pure-Python exact exhaustion with arbitrary free non-$H$ $G$-edges: Claim A (`128` graphs, $n = 6$); Claim B (`128` at $\|N_u^0\|=2$, `4,096` at $\|N_u^0\|=3$); Claims C & D1 across overlaps `2, 1, 0` ($n = 7, 8, 9$; `78/512` local states; `139,264` post-prune extra-edge configs); Claim C with $H$-isolated common $G$-neighbor $x \in I_0$ (`546` configs, $n = 8$); Claim D2 (`286` configs); Claim D3 (`184` configs); B1 dichotomy; B7 ($\Delta \in [7,29]$ vs $\Delta = 6$); B8 Subcases 4.1A/B at $\Delta = 10$; KST $\|U\| \le 3$ at $\Delta = 10$ | **PASS (`0` survivors/violations):** Claim A `0/128`; Claim B `2/128` & `2/4096` surviving graphs, `0` violations; Claims C & D1 `0` survivors at all overlaps + isolated-$x$; D2 `0/286`; D3 `0/184`; B7 tight at $\Delta = 7$ (fails at $\Delta = 6$: $22 > 20$); B8 at $\Delta = 10$ gives $\min\|Y\| = 5$ (4.1A) and tight $\min\|Y\| = 3$ (4.1B); KST at $\Delta = 10$ gives `[36, 36, 37, 40] ≤ 40`. |
| `test_b1_b7_concrete.py` | All `1,100` labeled graphs for $H - U$ on $m \in \{0..5\}$ vertices (Lemma B1); tamper witness dropping `hdel_mem` in B7; exact $\Delta = 9$ failure witnesses across KST, CaseU4, CaseU5 | **PASS:** `80` graphs with $\sum t_C = 1$ (`15` $K_3$, `65` $\le 2$ edges), `0` B1 failures; dropping `hdel_mem` breaks B7's `Uge2 = ∅ => |S| ≤ 25` bound ($C_0 = K_3$ with 8 leaves/vertex at $\Delta = 10$ has $|S| = 27 > 25$); all 4 $\Delta = 10$ barriers fail at $\Delta = 9$. |
| `test_sharpness_d10.py` | Exact construction of `hairyK5Delta Δ` from `PLAN_1B.md:644–647` for $\Delta = 10$ and $\Delta \in \{5..15\}$, plus `k3Witness` (`Fin 7`) | **PASS:** see §3 below. |

---

## 3. Sharpness Audit at $\Delta = 10$ (Hairy $K_5$)

Verified both analytically (`PROOF_1B_D10.md §1.3`) and computationally (`/tmp/ld10crit/test_sharpness_d10.py`) using the exact Boolean adjacency predicate `hairyK5DeltaAdj` from `PLAN_1B.md:644–647`:
- **$\Delta = 10$ (`hairyK5Delta 10`):**
  - Vertex count: $|V| = 5(10 - 3) = 35$ ($5$ core vertices `0..4`, $30$ pendant leaves `5..34`, $6$ per core vertex).
  - Simple graph: irreflexive and symmetric verified across all $35 \times 35$ pairs.
  - Exact degrees: $\deg(u) = 10$ for $u < 5$ and $\deg(u) = 1$ for $5 \le u < 35$, so $\Delta(H_{3,10}) = 10$.
  - Exact edge count: $|E(H_{3,10})| = \binom{5}{2} + 5 \cdot 6 = 40 = 5(10) - 10$.
  - Strong clique: verified both via direct $\operatorname{StrongAdj}$ AND exact BFS in the line graph $L(H_{3,10})$ across all $40 \times 40 = 1{,}600$ edge pairs ($\max \operatorname{dist}_L = 2$).
  - $C_6$-free: verified by exhaustive simple 6-cycle search on all 35 vertices (`has_C6 = False`).
- **General $\Delta \ge 10$:** Verified identically for all $\Delta \in \{5..15\}$, and every proof step in `LD3/Sanity.lean:45–256` (`hairyK5Delta_degree_core` takes `hΔ : 5 ≤ Δ`) holds verbatim for all `10 ≤ Δ`.

---

## 4. Lean 4 Plan Audit (`PLAN_1B.md`)

### 4.1 Direct `rg` / `read_file` Verification of Cited Mathlib, `LD3`, and `CCKP43` Declarations

Every declaration cited in `PLAN_1B.md` §3.1, §3.2, and proof sketches was directly checked against `/workspace/conjectures/formal-conjectures/.lake/packages/mathlib/Mathlib/`, `STRC6/ld3/src/LD3/`, and `STRC6/cckp43/src/CCKP43/`:

#### Pinned Mathlib Declarations (23/23 Exact Match)
| Declaration | Verified `Mathlib/...` `file:line` | Type Matches Plan Usage? |
|---|---|---|
| `Finset.card_pos` / `one_le_card` | `Data/Finset/Card.lean:78, 79` | Exact (`0 < #s ↔ s.Nonempty`, `1 ≤ #s ↔ s.Nonempty`) |
| `Finset.card_insert_of_notMem` / `card_insert_le` | `Data/Finset/Card.lean:104, 109` | Exact |
| `Finset.card_image_le` / `card_image_of_injOn` | `Data/Finset/Card.lean:230, 236` | Exact (also `card_image_of_injective` at `L254`) |
| `Finset.eq_of_subset_of_card_le` | `Data/Finset/Card.lean:282` | Exact (`s ⊆ t → #t ≤ #s → s = t`) |
| `Finset.card_union_le` | `Data/Finset/Card.lean:576` | Exact |
| `Finset.card_sdiff_add_card_eq_card` | `Data/Finset/Card.lean:592` | Exact (`s ⊆ t → #(t \ s) + #s = #t`) |
| `Finset.card_eq_one` / `card_eq_two` / `card_eq_three` | `Data/Finset/Card.lean:680, 783, 789` | Exact |
| `Finset.one_lt_card` / `two_lt_card` | `Data/Finset/Card.lean:734, 814` | Exact |
| `Finset.exists_max_image` / `exists_min_image` | `Data/Finset/Max.lean:528, 534` | Exact |
| `Finset.sum_pair` (`@[to_additive]` of `prod_pair`) | `Algebra/BigOperators/Group/Finset/Basic.lean:86` | Exact |
| `Finset.card_biUnion_le` | `Algebra/BigOperators/Group/Finset/Basic.lean:976` | Exact (`#(s.biUnion t) ≤ ∑ a ∈ s, #(t a)`) |
| `Finset.sum_le_sum_of_subset` (`@[to_additive]`) | `Algebra/Order/BigOperators/Group/Finset.lean:446` | Exact (for `ℕ` with `CanonicallyOrderedAdd`) |
| `Fintype.card_coe` | `Data/Fintype/Card.lean:366` | Exact (`Fintype.card s = #s`) |
| `Nat.card_eq_fintype_card` | `SetTheory/Cardinal/Finite.lean:45` | Exact (`Nat.card α = Fintype.card α`) |
| `Sym2.map` / `Sym2.map.injective` | `Data/Sym/Sym2.lean:252, 273` | Exact |
| `SimpleGraph.mem_edgeFinset` / `card_edgeFinset_le_card_choose_two` | `Combinatorics/SimpleGraph/Finite.lean:68, 144` | Exact |
| `SimpleGraph.card_neighborSet_eq_degree` / `degree_le_maxDegree` | `Combinatorics/SimpleGraph/Finite.lean:246, 483` | Exact (also `degree_lt_card_verts` at `L351`) |
| `SimpleGraph.maxDegree_le_of_forall_degree_le` / `maxDegree_bot_eq_zero` | `Combinatorics/SimpleGraph/Finite.lean:495, 507` | Exact |
| `SimpleGraph.sum_degrees_eq_twice_card_edges` | `Combinatorics/SimpleGraph/DegreeSum.lean:102` | Exact |
| `SimpleGraph.induce_adj` | `Combinatorics/SimpleGraph/Maps.lean:230` | Exact |
| `SimpleGraph.lineGraph` / `SimpleGraph.edist` | `Combinatorics/SimpleGraph/LineGraph.lean:34`, `Metric.lean:55` | Exact |

#### Read-Only Verified `LD3` & `CCKP43` Declarations (28/28 Exact Match)
| Declaration | Verified Source `file:line` | Exact Signature / Compatibility Check |
|---|---|---|
| `CCKP43.IsStrongCliqueSet` / `strongAdj_iff_lineGraph_edist_le_two` | `CCKP43/Defs.lean:30, 79` | Exact match |
| `CCKP43.list_to_isCycle` / `isCycle_exists_two_adj` | `CCKP43/Defs.lean:424, 511` | Exact match |
| `LD3.IsC6Free` / `edgeInducedGraph` / `_le` / `_edgeFinset` / `_degree_le` | `LD3/Defs.lean:22, 36, 42, 47, 57` | Exact match |
| `LD3.matchingNumber_le_five` | `LD3/Defs.lean:146` | Exact match |
| `LD3.delGraph` / `compHalfSum` / `delGraph_edges_zero_of_compHalfSum_zero` | `LD3/TutteBergeEasy.lean:18, 23, 279` | Exact match |
| `LD3.tutte_berge_exists` | `LD3/TutteBerge.lean:265` | Exact match |
| `LD3.K33_contains_C6` / `P3_weak_C6` / `step5_bipartite_C6_common_nbrs` / `card_inter_tri_bound` / `card_edgeFinset_le_sum_deg_add_del` | `LD3/CommonC6.lean:17, 46, 124, 248, 429` | Exact match (`step5` needs only `Disjoint U I₀`) |
| `LD3.case_U_le_3` | `LD3/KST.lean:242` | **Verified takes `(hΔ : 10 ≤ Δ)`!** Directly reusable unchanged |
| `LD3.exists_unique_comp_of_compHalfSum_one` / `k3_u4_accounting` / `u4_triple_inter_bound` | `LD3/CaseU4.lean:33, 124, 271` | Exact match; zero private items needed by `LD10/CaseU4_D10.lean` |
| `LD3.complDegIn` / `degIn_add_complDegIn` / `step4_u5_accounting` | `LD3/CaseU5_Accounting.lean:16, 19, 57` | Exact match |
| `LD3.case_U5_compl_maxdeg_le_one` (`6 ≤ Δ`) / `u5_p3weak_trigger` (`7 ≤ Δ`) | `LD3/CaseU5_Accounting.lean:208, 415` | Exact match |

### 4.2 Compliance Checklist Against Brief Requirements

- **Signature faithfulness (`LD10` vs `PROOF_1B_D10.md`):** All 12 declarations (`B1`–`B11` + Theorem 1B & 2 corollaries) match `PROOF_1B_D10.md` 1-to-1; internal `CaseU4_K3` / `CaseU4_D10` / `CaseU5_Algebra_D10` match `LD3`'s calling conventions (`open scoped Classical`, `hdeg : ∀ v, G.degree v ≤ Δ`, subtraction-free `ℕ` arithmetic).
- **`LD3` immutability:** Strictly enforced — all new/forked code lives in `STRC6/ld10/src/LD10/`; `LD3/CaseU5_Algebra.lean` is neither edited nor imported; `STRC6/ld3/HASHES.sha256` (`10/10 OK`) and `STRC6/cckp43/HASHES.sha256` (`8/8 OK`) are verified untouched.
- **Targeted imports & hygiene:** Zero `import Mathlib`, zero `import Mathlib.Tactic.*`, zero `interval_cases`, zero `sorry`/`admit`/`native_decide`/`axiom`/`#eval`/`set_option`/`local instance`. (See `MINOR-2` regarding comments/docstrings.)
- **`DecidableRel` handling:** `LD10/Main.lean` replicates `LD3/Main.lean:16–95` verbatim (`Nat.card` bridge outside `open scoped Classical`). **However**, `LD10/Sanity.lean` S4 has a `DecidableRel`/`DecidableEq` diamond (`MAJOR-1`).
- **Module sizes & memory budget (`<= ~600 LOC, <= ~260 MB`):** `CaseU4_K3` (`410–470 LOC, ≤ 240 MB`), `CaseU4_D10` (`270–310 LOC, ≤ 230 MB`), `Main` (`95–105 LOC, ≤ 160 MB`), `Sanity` (`290–330 LOC, ≤ 190 MB`) are comfortably inside budget. **However**, `CaseU5_Algebra_D10` (`590–615 LOC, 250–260 MB`, forked from `LD3/CaseU5_Algebra.lean` at `579 LOC / 257 MB`) sits right on/above both ceilings (`MAJOR-2`).
- **Final statement purity & non-vacuity:** `c6free_strongClique_le_d10`, `c6free_strongClique_le_maxDegree_d10`, `c6free_strongClique_le_fin_d10` use 100% pure Lean/Mathlib head symbols and caller's `[DecidableRel G.Adj]`; non-vacuity and sharpness are established by `hairyK5Delta_sharp` (`∀ Δ ≥ 10`), `hairyK5Delta10_concrete` (`Δ = 10, Fin 35, |C| = 40`), and `empty_graph_nonvacuity_d10` (`Fin 0`).

---

## 5. Findings and Concrete Fixes

### BLOCKING Findings
*None (`0` BLOCKING findings).*

### MAJOR Findings

#### `MAJOR-1`: `DecidableRel` and `DecidableEq` Instance Diamonds in `LD10/Sanity.lean` S4 (`k3_killer_nonvacuity_d7`)
- **Location:** [PLAN_1B.md lines 686–699](file:///workspace/research/STRC6/ld10/PLAN_1B.md#L686-L699) (and Gate 3 line 779).
- **Problem:** `PLAN_1B.md` defines a global default-priority instance `instance instDecidableRelK3WitnessAdj : DecidableRel k3Witness.Adj` right before `section ClassicalSanity; open scoped Classical`, and then instantiates `LD10.case_U_eq_4_k3_killer` on `k3Witness : SimpleGraph (Fin 7)`. Because `LD10.case_U_eq_4_k3_killer` lives in `LD10/CaseU4_K3.lean` under `open scoped Classical` with **no** `[DecidableRel G.Adj]` and **no** `[DecidableEq V]` parameters:
  1. Its `hdeg : ∀ v : V, G.degree v ≤ Δ` embeds `Classical.propDecidable` (`Fintype (G.neighborSet v)`), whereas inside `Sanity.lean` default-priority `instDecidableRelK3WitnessAdj` (priority 1000) beats `Classical.propDecidable` (priority 10). Any `have hdeg : ∀ v : Fin 7, k3Witness.degree v ≤ 7 := ...` will fail definitional unification when passed to `case_U_eq_4_k3_killer` (the `MAJOR-4` diamond!).
  2. Its `hC₀ : C₀ = {p, q, r}` elaborates `{p, q, r}` with `Classical.decEq V`, whereas at `V = Fin 7`, default-priority `instDecidableEqFin 7` yields a non-definitionally-equal `Finset.insert` tree (passing `rfl` for `hC₀` will fail).
- **Concrete Fix:**
  1. **Remove `instance instDecidableRelK3WitnessAdj`** (it is unused: `k3Witness` is never passed to any `[DecidableRel G.Adj]` theorem in `Main.lean`, and `symm`/`loopless` on `k3WitnessAdj u v = true` use `Bool` decidability directly). Without `instDecidableRelK3WitnessAdj`, inside `section ClassicalSanity` `k3Witness.degree v ≤ 7` follows in one line from `Nat.le_of_lt (k3Witness.degree_lt_card_verts v)` (`Combinatorics/SimpleGraph/Finite.lean:351`) using the exact `Classical` instance! *(Alternatively, if `instDecidableRelK3WitnessAdj` is retained, bridge `hdeg` through `Nat.card` identically to `Main.lean`: `fun v => by rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]; ...` directly in the argument slot.)* Update Gate 3 (`PLAN_1B.md:779`) if removed.
  2. Prove `hC₀` by propositional extensionality (`by ext x; simp [C₀]`) directly in the argument slot of `case_U_eq_4_k3_killer`, never `rfl`.

#### `MAJOR-2`: `LD10/CaseU5_Algebra_D10.lean` Sits At/Over Both the `<= ~600 LOC` and `<= ~260 MB` Ceilings — Promote Risk R1's Split Upfront
- **Location:** [PLAN_1B.md lines 143, 167, 501, 715](file:///workspace/research/STRC6/ld10/PLAN_1B.md#L167).
- **Problem:** Verified `LD3/CaseU5_Algebra.lean` is already `579` LOC and peaked at `257 MB` anon+shmem (`LD3/BUILD_REPORT.md:22`), leaving only `3 MB` below `260 MB` and `21` LOC below `600 LOC`. Adding `+25–35` LOC (for public `nonEdgeCount` + the P10-A `f a = 0` branch inside the already-165-line `u5_subcase_B_card_ge_two_d10`) gives `~600–615 LOC` and risks `260–270 MB`, likely forcing a mid-build split anyway.
- **Concrete Fix:** Promote Risk R1's already-designed 1-step split from fallback to the **primary** 6-module layout:
  1. **`LD10/CaseU5_SumBound.lean`** (`~195 LOC`, est. `≤ 195 MB`; imports `LD3.CaseU5_Accounting`, `Mathlib.Data.Finset.Max`): `exists_two_min_image`, public `nonEdgeCount` + its 4 private helpers, and Lemma B9 (`u5_compl_nbr_sum_bound_strong`).
  2. **`LD10/CaseU5_Algebra_D10.lean`** (`~410 LOC`, est. `≤ 225 MB`; imports `LD10.CaseU5_SumBound`): Lemma B10 (`u5_subcase_B_card_one_d10`, `u5_subcase_B_card_ge_two_d10`) and Theorem B11 (`case_U_eq_5_d10`).
  3. Update `replay.sh` (`MODULES=(CaseU4_K3 CaseU4_D10 CaseU5_SumBound CaseU5_Algebra_D10 Main Sanity)`), Module DAG, and Gate 5 (`6` modules). Every module then stays cleanly `≤ 470 LOC` and `≤ ~240 MB`.

### MINOR Findings

#### `MINOR-1`: `PLAN_1B.md` §6.1 `replay.sh` Omits Two Safeguards Promised in Risk R5
- **Location:** [PLAN_1B.md lines 719 vs 732–764](file:///workspace/research/STRC6/ld10/PLAN_1B.md#L732-L764).
- **Problem:** Risk R5 promises that the build script checks upstream `HASHES.sha256` **before and after** build and checks whether `/tmp/cckp43` and `/tmp/ld3` `.olean`s exist (rebuilding if absent), whereas the §6.1 `replay.sh` snippet only checks `HASHES.sha256` before build and assumes `/tmp/cckp43` and `/tmp/ld3` are already populated.
- **Concrete Fix:** Add pre-flight `.olean` checks (`test -f "${CCKP}/CCKP43/Claim46_Main.olean"` and `test -f "${LD3_OUT}/LD3/CaseU5_Accounting.olean"`, invoking `/workspace/research/STRC6/ld3/replay.sh` or failing clearly if absent) and re-run both `sha256sum -c HASHES.sha256` checks at the end of `replay.sh`.

#### `MINOR-2`: Keep Gate 3 Banned Regex Tokens Out of Comments/Docstrings
- **Location:** [PLAN_1B.md lines 425, 777–778](file:///workspace/research/STRC6/ld10/PLAN_1B.md#L777-L778).
- **Problem:** Gate 3's extended grep pattern (`interval_cases|set_option|local instance|\baxiom\b|...`) matches comments/docstrings too; `PLAN_1B.md:425` includes `-- ... zero interval_cases` in its sketch comment (mirroring the harmless docstring hit noted in `LD3/BUILD_REPORT.md:91`).
- **Concrete Fix:** Avoid writing any Gate 3 regex token even in comments/docstrings across `STRC6/ld10/src/LD10/*.lean` so both static hygiene greps return literally `0` matches cleanly.

#### `MINOR-3`: One-Clause Note on `PROOF_1A` Lemma 4.3 in `PROOF_1B_D10.md` §3.2 Lemma B4
- **Location:** [PROOF_1B_D10.md line 159](file:///workspace/research/STRC6/ld10/PROOF_1B_D10.md#L159) vs. [PROOF_1A.md line 193](file:///workspace/research/STRC6/ld3/PROOF_1A.md#L193).
- **Problem:** `PROOF_1B_D10.md` §3.2 omits $H$-independence of $I_0$ (`hdel_mem` is only added in Theorem B7), while citing `PROOF_1A` Lemma 4.3(3) (`LD3.step5_bipartite_C6_common_nbrs`). Although `PROOF_1A` Lemma 4.3's prose mentioned "$I_0$ is independent in $H$", neither its proof nor `LD3.step5_bipartite_C6_common_nbrs` (`CommonC6.lean:124`) uses that hypothesis (only `Disjoint U I₀` is required, as noted in `PROOF_1B_D10.md:63`).
- **Concrete Fix:** Optionally note parenthetically at line 159 that `LD3.step5_bipartite_C6_common_nbrs` requires only $U \cap I_0 = \emptyset$ (not $H$-independence of $I_0$). Zero impact on mathematical or Lean soundness.

#### `MINOR-4`: `LD10/Sanity.lean` S4 (`k3_killer_nonvacuity_d7`) Statement Only Asserts `3 ≤ 25`
- **Location:** [PLAN_1B.md lines 696–698](file:///workspace/research/STRC6/ld10/PLAN_1B.md#L696-L698).
- **Problem:** Like `LD3.empty_graph_nonvacuity`, the conclusion `({s(4,5), s(5,6), s(6,4)} : Finset _).card ≤ 5 * 7 - 10` is numerically `3 ≤ 25` without mentioning `k3Witness` or `case_U_eq_4_k3_killer` in its type, and `k3Witness` only exercises `|U_{≥ 2}| = 0`.
- **Concrete Fix:** Acceptable as a minimal consistency check on `case_U_eq_4_k3_killer`'s hypotheses at $\Delta = 7$, provided the proof explicitly invokes `LD10.case_U_eq_4_k3_killer` (and optionally conjoins `IsC6Free k3Witness ∧ IsStrongCliqueSet k3Witness S` into the statement, or the independent Verify session checks that the proof term references `LD10.case_U_eq_4_k3_killer`).

---

Verdict: READY-AFTER-FIXES
