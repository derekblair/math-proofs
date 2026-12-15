# Adversarial Critique: Target Theorem 1C ($\Delta \ge 8$) Proof & `LD8` Lean 4 Plan

- **Date:** 2026-11-29 (PST)
- **Reviewer:** Fresh, independent, adversarial critique session (`LD8CRIT`; read-only outside `STRC6/ld8/CRITIQUE_1C.md(+.sha256)` and `/tmp/ld8crit/`; zero Lean runs, zero SAT solvers, zero installs/git/web/sends; zero touches to `W=29`, `memacct.py`, the guard, `LTS189`, `STRC6/ld3/`, `STRC6/ld10/`, `STRC6/cckp43/`).
- **Inputs Audited:**
  - Human proof: [PROOF_1C_D8.md](file:///workspace/research/STRC6/ld8/PROOF_1C_D8.md) (`sha256sum -c PROOF_1C_D8.md.sha256`: `OK`)
  - Lean 4 plan: [PLAN_1C.md](file:///workspace/research/STRC6/ld8/PLAN_1C.md) (`sha256sum -c PLAN_1C.md.sha256`: `OK`)
  - Read-only verified baselines: `STRC6/cckp43/src/CCKP43/*.lean` (`8/8 OK`), `STRC6/ld3/src/LD3/*.lean` (`10/10 OK`), `STRC6/ld10/src/LD10/*.lean` (`6/6 OK`), [PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md), [PROOF_1B_D10.md](file:///workspace/research/STRC6/ld10/PROOF_1B_D10.md), [CRITIQUE_1B.md](file:///workspace/research/STRC6/ld10/CRITIQUE_1B.md), pinned Mathlib `/workspace/conjectures/formal-conjectures/.lake/packages/mathlib`.
  - Background: [PUSHDOWN_DESIGN.md](file:///workspace/research/STRC6/d6/PUSHDOWN_DESIGN.md), [PDREV.md](file:///workspace/research/STRC6/d6/PDREV.md).

*(Written incrementally item by item per [BRIEF_LD8CRIT.md](file:///workspace/research/STRC6/BRIEF_LD8CRIT.md).)*

---

## 1. Exhaustive Audit of Every $\Delta \ge 9$ / $\Delta \ge 10$ Barrier in `PROOF_1A.md`, `PROOF_1B_D10.md`, `LD3`, and `LD10`

We ran `rg` across all theorem/lemma signatures and $\Delta$-inequalities in `STRC6/ld3/src/LD3/*.lean`, `STRC6/ld10/src/LD10/*.lean`, [PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md), and [PROOF_1B_D10.md](file:///workspace/research/STRC6/ld10/PROOF_1B_D10.md), verifying every row of `PROOF_1C_D8.md` §1.3 directly against the Lean source:

| Upstream Item | Verified Source (`file:line`) | Sharpest Valid $\Delta$ | Exact Check at $\Delta = 9$ / $\Delta = 8$ | Barrier Listed in `PROOF_1C_D8.md`? |
|---|---|---|---|---|
| `LD3.matchingNumber_le_five` | `LD3/Defs.lean:146` | $\Delta$-free | Valid verbatim | Reused verbatim |
| `LD3.tutte_berge_exists` | `LD3/TutteBerge.lean:265` | $\Delta$-free | Valid verbatim | Reused verbatim |
| `LD3.K33_contains_C6`, `P3_weak_C6`, `step5_bipartite_C6_common_nbrs`, `card_inter_tri_bound` | `LD3/CommonC6.lean:17,46,124,248` | $\Delta$-free | Valid verbatim (`step5` only needs `Disjoint U I₀`) | Reused verbatim |
| `LD3.case_U_le_3` (`|U| = 0, 1, 2, 3`) | `LD3/KST.lean:242–276` (`10 ≤ Δ`) | $|U|=0$: $10$; $|U|=1,2$: $9$; $|U|=3$: $10$ | Fails at $\Delta = 9$ (`|U|=0`: $36>35$, `|U|=3`: $37>35$) and $\Delta = 8$ (`|U|=0..3`: $36,34,33,34 > 30$) | **Yes — Barriers 1A/1B/1C (`P8-A`) & Barrier 2 (`P8-B`)** |
| `LD10.case_U_eq_4_k3_killer` | `LD10/CaseU4_K3.lean:812` (`7 ≤ Δ`) | **$\Delta \ge 7$** | $\Delta=9$: $\max(28,27,25)=28\le 35$; $\Delta=8$: $\max(26,26,25)=26\le 30$ | Reused verbatim |
| `LD3.k3_u4_accounting`, `LD3.u4_triple_inter_bound` | `LD3/CaseU4.lean:124,271` | $\Delta$-free | Valid verbatim (checked `k3_u4_accounting` does NOT assume `C₀.Nonempty`, so `C₀ = ∅` works directly) | Reused verbatim |
| `LD10.case_U_eq_4_d10` Subcase 4.0 ($\sum t_C = 0$) & Branch 2 ($|E(H[C_0])| \le 2$) | `LD10/CaseU4_D10.lean:47,62–65,100–103,177,270` (`10 ≤ Δ`) | **$\Delta \ge 10$** | Fails at $\Delta = 9$ ($4\Delta=36>35$; budget $\le 2$; 4.1B $|Y|\ge 2<3$) & $\Delta = 8$ ($4\Delta=32>30$; budget $\le 3$) | **Yes — Barriers 3A & 3B (`P8-C`)** |
| `LD3.step4_u5_accounting` | `LD3/CaseU5_Accounting.lean:57` | $\Delta$-free (`5Δ ≥ 10` for $\Delta \ge 2$) | Valid verbatim | Reused verbatim |
| `LD3.case_U5_compl_maxdeg_le_one` | `LD3/CaseU5_Accounting.lean:208` (`6 ≤ Δ`) | **$\Delta \ge 6$** | Valid verbatim at $\Delta \ge 8$ | Reused verbatim |
| `LD3.u5_p3weak_trigger` | `LD3/CaseU5_Accounting.lean:415` (`7 ≤ Δ`) | **$\Delta \ge 7$** (conditional on $M_a+M_b+3 \le \Delta + d_c$) | At $\Delta=8, d_c\le 2$: $2M_a \le M_a+M_b \le 7 \implies M_a\le 3 \implies 3 \le |S_c\cap S_a|$ | Reused verbatim |
| `LD10.u5_compl_nbr_sum_bound_strong` | `LD10/CaseU5_SumBound.lean:79` | $\Delta$-free | Valid verbatim (sharpened in Lemma C16) | Reused / sharpened |
| `LD10/CaseU5_Algebra_D10.lean` (`B ≠ ∅`) | `LD10/CaseU5_Algebra_D10.lean` (`10 ≤ Δ`) | **$\Delta \ge 10$** ($M_a+M_b \le d_c+7$) | Fails at $\Delta = 9$ (needs $\le d_c+6$) & $\Delta = 8$ (needs $\le d_c+5$ or `P3+u`) | **Yes — Barrier 4 (`P8-D`)** |
| `LD10/Sanity.lean` (`hairyK5Delta_degree_core`) | `LD10/Sanity.lean:58` (`5 ≤ Δ`) | **$\Delta \ge 5$** | Valid verbatim at $\Delta = 8, 9$ | Re-wrapped in `LD8/Sanity.lean` |

**Audit Result (Barriers):** **COMPLETE (`0` missed barriers).** Every $\Delta \ge 9$ or $\Delta \ge 10$ dependency in `PROOF_1A.md`, `PROOF_1B_D10.md`, `LD3`, and `LD10` is accurately accounted for in `PROOF_1C_D8.md` §1.3 and falls into Barriers 1–4.

---

## 2. Barrier 1 (`P8-A`, `PROOF_1C_D8.md` §2): Line-by-Line Audit & Exact Brute Force

### 2.1 Line-by-Line Mathematical Audit (Lemmas C1–C5, Theorem C6)
- **Lemma C1 (`conn_p5free_edges_le_card`, `L80–103`):**
  - *Case 1 (no $P_4$, $m \ge 5$):* Extracts $P_3$ $(v, u, w)$ via connectivity; proves every edge $xy$ is incident to $u$. Subcases (1) $\{x,y\}=\{v,w\}$ (triangle + external vertex $z$ gives $P_4$), (2) $|\{x,y\}\cap\{v,w\}|=1$ (direct $P_4$), and (3) $\{x,y\}\cap\{v,w\}=\emptyset$ (first hit $p_r \in \{x,y\}$ on a simple path from $u$ to $x$: $r=1 \implies (w,u,p_1,y')$, $r\ge 2 \implies (p_{r-2},p_{r-1},p_r,y')$) are exhaustive and vertex-distinct; yields $|E(K)| = \deg_K(u) \le m - 1 \le m$. **SOUND.**
  - *Case 2 (contains $P_4$ $(a, b, c, d)$, $m \ge 5$):* $Z := W \setminus S_0$ ($|Z| \ge 1$), $Z_1 := \{z \in Z : zb \lor zc\}$. All five $P_5$ obstructions ($za$, $zd$, $zb \land zc$, $zz'$ for $z \in Z_1, z' \in Z$) are pairwise-distinct 5-vertex paths. Connectivity forces $Z = Z_1$, so every $z \in Z$ has $\deg_K(z) = 1$ into $\{b, c\}$ and $|E(K)| = |E(K[S_0])| + (m - 4)$. Picking $z_0 \in Z$ (WLOG $z_0 b \in E$) forbids $ad$ (`(z₀,b,a,d,c)`) and $ac$ (`(z₀,b,a,c,d)`), forcing $|E(K[S_0])| \le 4$ and $|E(K)| \le m$. *(Note: $m \ge 5$ is essential since $K_4$ has $6 > 4$ edges; $m = 5$ is tight via $K_3$ with two pendant leaves at one vertex.)* **SOUND.**
- **Lemma C2 (`p5free_card_edges_le`, `L105–114`):** $\mathrm{ex}_{P_5}(d) = 6\lfloor d/4\rfloor + \binom{d \bmod 4}{2}$ superadditivity verified on all $16$ residue pairs $(r_1, r_2) \in \{0..3\}^2$; $m \le \mathrm{ex}_{P_5}(m)$ holds for all $m \ge 5$ (and $m=4$); connected-component induction applies Lemma C1 for $m \ge 5$ and $\binom{m}{2} = \mathrm{ex}_{P_5}(m)$ for $m \le 4$; $F$ $C_6$-free $\implies F[N_F(v)]$ $P_5$-free (closing with $v$). **SOUND.**
- **Lemma C3 (`c6free_bipartite_NR_bound`, `L120–142`, `PDREV.md` Fix Applied):**
  - Verifies that `PDREV.md`'s fix (`c(k) := 2 if k ≥ 2 else 1` replacing `min(2, d - s)`) is applied correctly.
  - Pairwise disjointness of $A(r_1)$ ($r_1 \in R_{\ge 3}$) against $A(r_2)$ ($r_2 \in R_{\ge 3} \cup R_2, r_2 \neq r_1$) is sound via simple $C_6$ $(v, w_1, r_1, w_2, r_2, w_3)$.
  - Subtraction-free 3-way disjunction (`eNR ≤ 2r ∨ eNR + 4 ≤ d + 2r ∨ eNR + 1 ≤ d + r`) holds unconditionally for ALL $d, r \in \mathbb{N}$ (at $q=0$: $e \le 2r$; at $q \ge 1, s+2 \le d$: $e + 2q \le s + 2r \implies e + 4 \le d + 2r$; at $q \ge 1, d \le s+1$: $R_2 = \emptyset \implies e + q \le s + r \implies e + 1 \le d + r$). **SOUND.**
  - *Minor remark on `L200`:* The Python summary at `L200` states `eNR_pdrev(d, r) == eNR_disj(d, r) == exact_SAT_max(d, r)` over "ALL $(d, r)$ with $d + r \le 10$"; exact verification shows this equality holds for all $d \ge 2, r \ge 1$ (which includes every call site of Lemma C3(2) in Lemma C5, all having $d \ge 6$), while for degenerate $d \in \{0, 1\}$ or $r = 0$ the 3-way disjunction is a strictly looser (still 100% valid) upper bound (e.g. $d=1, r=3$: exact $= \text{PDREV} = 3 < \text{disj} = 6$). Zero impact on soundness.
- **Lemma C4 (`c6free_R_card_one_p3free`, `L148–157`):** For $d \ge 5$ and $|A| \ge d - 1 \ge 4$, any $P_3$ $(w_2, w_3, w_4)$ in $F[N]$ hits $A$ at $w_2$ or $w_4$ (since $|N \setminus A| \le 1$) and leaves $w_1 \in A \setminus \{w_2, w_3, w_4\}$, giving simple $C_6$ $(v, w_1, r, w_2, w_3, w_4)$; handshake gives $2|E(F[N])| \le d$. **SOUND.**
- **Lemma C5 (`c6free_card_edges_le_h8`, `L163–188`) & Theorem C6 (`case_U_le_2_d8`, `L190–196`):** Every $(t, n, d)$ branch (including all even $n < 2t+1$ and $r = 0$) checked verbatim: $t=3 \implies \le 14$, $t=4 \implies \le 22$, $t=5 \implies \le 30$ (tight at $d=8, r=2$: $8+12+9+1=30$, and $d=9, r=1$: $9+12+9+0=30$). Superadditivity and monotonicity of $h'' = (0, 3, 10, 14, 22, 30)$ verified across all pairs; at $\Delta = 8$ all three $|U| \in \{0,1,2\}$ hit $30 = 5(8)-10$ tightly; at $\Delta = 9$ they give $30, 31, 32 \le 35$. **SOUND.**

### 2.2 Independent Exact Pure-Python Verification (`/tmp/ld8crit/test_p8a.py`)
- Executed under `ulimit -v 1200000`, `nice -n 19`, `timeout 300`, pure Python (**zero SAT**):
  - All $2^{\binom{d}{2}}$ labeled graphs for $d \in \{1..6\}$ (up to $32{,}768$ graphs at $d = 6$): exact $\mathrm{ex}(d, P_5) = (0, 1, 3, 6, 6, 7)$, exact connected max for $d \in \{5, 6\}$ equals $d$, and **`0` failures** of Lemma C1's Case 1 star and Case 2 bounds.
  - Exact pure-Python branch-and-bound for $C_6$-free bipartite $e_F(N, R)$ over all $d + r \le 10$: **`0` violations** of either Lemma C3(1) or Lemma C3(2); exact maxima at `PDREV`'s three bug-catch points confirmed as $(4,2) \to 5$, $(6,2) \to 7$, $(8,2) \to 9$ (matching corrected Lemma C3(1) and (2) identically).
  - Exhaustive check of Lemma C4 at $d = 5$ across all $6{,}144$ $(A, F[N])$ configurations (`|A| ∈ {4, 5}`, all $2^{10}$ graphs on $N$): **`0` failures**.
  - Full $(t, n, d)$ verification of Lemma C5, superadditivity of $h''$, Theorem C6 at $\Delta \in \{8..11\}$, and exact brute-force $\mathrm{ex}(6, C_6) = 11 \le 14$: **ALL PASS**.

---

## 3. Barrier 2 (`P8-B`, `PROOF_1C_D8.md` §3): Line-by-Line Audit & Exact Brute Force

### 3.1 Line-by-Line Mathematical Audit (Lemmas C7–C10, Theorem C11)
- **Lemma C7 (`extR3_vertex_cover_criterion`, `L211–223`):**
  - Clean 4-step proof assuming an external $H$-edge $uw \in E(H) = S$ ($u, w \notin C_0$).
  - Step 1: $|S_u|, |S_w| \le 2$ via Property (3) ($P_5$ in $F \le G[C_0]$ closes with $u$ or $w$).
  - Step 2: $Unc := C_0 \setminus (S_u \cup S_w)$ is independent in $F$ via strong-cliquehood of $\{u, w\}$ against any $xy \in E(F) \subseteq S$; Property (1) forces $|Unc| \le 2 \implies |S_u \cup S_w| \ge 3$.
  - Step 3 (cross-pair extraction): Handles **all** overlap configurations $(|S_u|, |S_w|, |S_u \cap S_w|) \in \{(1,2,0), (2,1,0), (2,2,0), (2,2,1)\}$ uniformly without case splits: $S_u \neq \emptyset$, $S_w \setminus \{a\} \neq \emptyset$ (else $|S_u \cup S_w| = |S_u| \le 2$), pick $b \in S_w \setminus \{a\}$ and $c \in (S_u \cup S_w) \setminus \{a, b\}$; then $\{c, b\}$ (if $c \in S_u$) or $\{a, c\}$ (if $c \in S_w$) is a second unordered cross-pair strictly distinct from $\{a, b\}$ (since $c \notin \{a, b\}$).
  - Step 4: Property (2) forces a $P_4$ in $F$ between at least one of the two distinct unordered cross-pairs, closing $(u, a', p_1, p_2, b', w, u)$ in $G$. Non-$H$ $G$-edges are handled cleanly ($S_u, S_w$ use $G$-adjacencies; $F = H[C_0] \le G[C_0]$). **SOUND.**
- **Lemma C8 (`extR3_F1_and_F2`, `L225–238`):** All 10 $P_4$s and 8 $P_5$s for $F_1$, and all 9 $P_4$s and 9 $P_5$s for $F_2$, verified explicitly (every edge present, every path simple, every triple hits an edge and a $P_5$-pair, at most 1 missing $P_4$-pair). **SOUND.**
- **Lemma C9 (`classify_five_vert_ge7_edges`, `L244–257`):** Complement classification for $|E(\bar F)| \le 3$ splits cleanly into Case A ($\Delta(\bar F) \ge 3 \implies K_4 + \text{pendant}$), Case B ($\Delta(\bar F) \le 2$, $K_3 \subseteq \bar F \implies K_2 \vee \overline{K_3}$), Case C.1 ($P_4 \subseteq \bar F \implies F_1$), Case C.2 (no $P_4$, $P_3 \subseteq \bar F \implies E(\bar F) \subseteq \{v_0 v_1, v_2 v_4, v_3 v_4\} \implies F \supseteq F_2$), Case C.3 ($\Delta(\bar F) \le 1$, matching of size $\le 2 \implies F \supseteq F_1$). **SOUND.**
  - *Tiny prose nit (`L245`):* States "four mutually exclusive / exhaustive cases"; Cases (3) and (4) are exhaustive with (1)–(2), NOT mutually exclusive (56 labeled graphs such as $K_5$ and $K_5 - e$ contain both $F_1$ and $F_2$). Zero soundness impact since the theorem is a disjunction.
- **Lemma C10 (`u3_accounting_exact`, `L263–268`) & Theorem C11 (`case_U_eq_3_d8`, `L270–298`):**
  - Checked `LD3/CaseU4.lean:124–268` directly: `hC₀_card : C₀.card ≤ 3` is used ONLY for `cx x ≤ 3`; replacing $|U| = 4$ with $|U| = 3$ gives Lemma C10 verbatim for $|C_0| = 5$.
  - Component extraction (`∑ t_C ≤ 2`, `|E(H - U)| ≥ 7` $\implies$ unique $C_0$ with $|C_0| = 5$, $|E(H - U)| = |E(H[C_0])| \ge 7$) is exhaustive across all partitions of $\sum t_C \le 2$.
  - Cases (3)–(4) reduce via Lemmas C8–C7 to a 5-vertex cover $C_0$, dispatched to Theorem C18 (zero circularity).
  - Cases (1)–(2) (`|E(H[C₀])| = 7`): at $\Delta \ge 9$, $3\Delta + 7 \le 5\Delta - 10$ holds directly ($34 \le 35$ at $\Delta = 9$). At $\Delta = 8$ with $|S| \ge 31$, Lemma C10(2) forces $|E(G[U])| = m_{\mathrm{ex}} = e = 0$.
    - *Subcase 2A ($K_2 \vee \overline{K_3}$):* Every $u \in U$ avoids hitting two vertices of $\{a_1, a_2, a_3\}$ (via $P_5$ $(a_i, p_1, a_k, p_2, a_j)$), so $c_u \le 3$; verified `LD3.u4_triple_inter_bound` (which does NOT require $|U| = 4$) gives $|Y| \ge 6 - c_{u_3} \ge 3 \implies$ `LD3.K33_contains_C6`.
    - *Subcase 2B ($K_4 + \text{pendant}$):* $P_5$ $(w_0, v_0, v_j, v_k, v_i)$ forces $c_u \le 2$ when $w_0 \in N_G(u)$ and $N_G(u) \cap C_0 \subseteq K_4$ ($c_u \le 4$) otherwise. When $c_{u_3} = 4$ ($N_G(u_3) \cap C_0 = K_4$), any $a \in N_G(u_i) \cap K_4$ ($i \in \{1,2\}$) combined with $z \in S_{u_i}^0 \cap S_{u_3}^0$ (`step5` gives $\ge \min(8-c_{u_i}, 4) - 1 \ge 3 \ge 1$) and distinct $q, b \in K_4 \setminus \{a\}$ forms simple $C_6$ $(u_i, a, q, b, u_3, z, u_i)$. Thus $c_{u_1}, c_{u_2} \le 1$, and `step5` + `card_inter_tri_bound` give $|S_{u_1}^0 \cap S_{u_2}^0| \ge 6 \ge 3$, $|S_{u_1}^0 \cap S_{u_3}^0| \ge 3 \ge 2$, $|S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge 6 + 3 - 8 = 1$, matching `LD3.P3_weak_C6` (`CommonC6.lean:46`) with $(a, b, c) = (u_2, u_3, u_1)$ verbatim! **SOUND.**

### 3.2 Independent Exact Pure-Python Verification (`/tmp/ld8crit/test_p8b.py`)
- Executed under `ulimit -v 1200000`, `nice -n 19`, `timeout 300`, pure Python (**zero SAT**):
  - Verified every single explicit path witness in Lemma C8 (`10` $P_4$s + `8` $P_5$s for $F_1$; `9` $P_4$s + `9` $P_5$s for $F_2$) and exhaustively tested all $32 \times 32 = 1{,}024$ $(S_u, S_w)$ pairs for both $F_1$ and $F_2$: **`0` survivors**.
  - Exhaustively classified all $176$ labeled $5$-vertex graphs with $|E| \ge 7$ out of $2^{10} = 1{,}024$: `20` $K_4+\text{pend}$, `10` $K_2 \vee \overline{K_3}$, `60` $F_1$-only, `30` $F_2$-only, `56` both $F_1$ and $F_2$, **`0` unclassified**; confirmed all $146$ graphs in Cases (3)–(4) satisfy all three `ExtR3Props`.
  - Exhaustively verified feasible $C_0$-neighborhood sets and all $18^3 = 5{,}832$ triples $(C_{u_1}, C_{u_2}, C_{u_3})$ for Subcases 2A & 2B at $\Delta = 8$: **ALL PASS (`0` failures)**.

---

## 4. Barrier 3 (`P9-C` & `P8-C`, `PROOF_1C_D8.md` §4): Line-by-Line Audit & Exact Brute Force

### 4.1 Line-by-Line Mathematical Audit (Lemma C12, Prop. C13, Lemma C14, Theorem C15)
- **Lemma C12 (`P3_plus_u_C6`, `L311–318`):** Given disjoint $U, I_0$, pairwise distinct $u, a, w, b \in U$ with $aw, wb \in E(G)$, $|S_u^0 \cap S_a^0| \ge 1$, $|S_u^0 \cap S_b^0| \ge 2$, picking $x \in S_u^0 \cap S_a^0$ and $y \in (S_u^0 \cap S_b^0) \setminus \{x\}$ forms simple $C_6$ $(u, x, a, w, b, y, u)$ (6 pairwise distinct vertices, 6 $G$-edges; arbitrary chords $uw, ab$ or non-$H$ $G$-edges allowed). The `p3_plus_u_trigger` corollary via `LD3.step5_bipartite_C6_common_nbrs` ($\max(g(u), g(a)) + 3 \le \Delta$ and $\max(g(u), g(b)) + 2 \le \Delta$, i.e. $\le 5, \le 6$ at $\Delta \ge 8$) is exact. **SOUND.**
- **Unified $|U| = 4$ Accounting (§4.2, `L322–331`):** Verified directly against `LD3/CaseU4.lean:124–268` that `LD3.k3_u4_accounting` does not require $C_0 \neq \emptyset$, so setting $C_0 := \emptyset$ when $\sum t_C = 0$ unifies Barriers 3A and 3B into $|E(G[U])| + e \le 11 - \Delta$ ($\le 2$ at $\Delta \ge 9$, $\le 3$ at $\Delta \ge 8$) while $H[C_0] \cong K_3$ dispatches to verified `LD10.case_U_eq_4_k3_killer` ($\Delta \ge 7$). **SOUND.**
- **Proposition C13 (`u4_p9c_center_rule`, `L339–349`, `PDREV.md` Fix Applied):** Verified `|B| ≥ 3`, `e_c = 0`, and all three orderings under tie-breaking by maximizing `d_c + c_c`; Ordering (iii) is genuinely impossible because $N \cap B$ always contains a vertex with $e_x = 0$. Yields $M_a + M_b \le d_c + c_c + 4$, closing $\Delta \ge 9$ via pure $K_{3,3}$ (`|Y| ≥ 9 - 4 - 2 = 3`). **SOUND.**
- **Lemma C14 (`u4_algebraic_d8`, Zero-Enumeration Algebraic Core for $|U| = 4, \Delta \ge 8$, `L357–385`):**
  - $\sum d_x = 2|E(G[U])| \le 6 < 8 \implies |B| \ge 1$.
  - *Case 1 ($|B| = 1$):* Forces $|E| = 3, e = 0, d_u = 0$, $G[U \setminus \{u\}] \cong K_3$, hence $aw, wb \in E(G)$, $ua, ub \notin E(G)$, $\max(g(u), g(a)) \le 5$, $\max(g(u), g(b)) \le 5$ (`P3+u`). **SOUND.**
  - *Case 2 ($|B| \ge 2$):*
    - $B_{\mathrm{ok}} := \{x \in B : d_x + c_x + 2e_x \le 5\} \neq \emptyset$: every $x \in B \setminus B_{\mathrm{ok}}$ has $e_x \ge 1$ and $|E| \ge 4 - |B|$, so $B_{\mathrm{ok}} = \emptyset \implies |E| + e \ge 4 > 3$.
    - Pure $\mathbb{N}$-key $4(d_x + c_x) + (3 - e_x)$: since $e_x \le e \le 3$, `3 - e_x` has zero $\mathbb{N}$-truncation and faithfully encodes lexicographic $(d_x + c_x, -e_x)$ over $B_{\mathrm{ok}}$.
    - Reduction: $M_a + M_b \le d_c + c_c + 5$ with $M_a \ge d_c + c_c$, $M_a \le M_b$, $d_c + c_c \le 4$ immediately gives $M_b \le 5$ and $2M_a \le 9 \implies M_a \le 4$.
    - *Ordering (i) ($g(b) \le g(c)$):* $2g(c) = (d_c + c_c) + (d_c + c_c + 2e_c) \le d_c + c_c + 5$ directly by $c \in B_{\mathrm{ok}}$.
    - *Ordering (ii) ($g(a) \le g(c) < g(b)$):* Need $e_c + g(b) \le 5$. At $d_c = 1$: edge $cw$ distinct from all $d_b$ edges at $b \implies 1 + d_b + e_c + e_b \le 3 \implies e_c + g(b) \le 5$. At $d_c = 0$: if $d_b + e_c + e_b \ge 3$, equality forces $d_b = |E|$, $e_a = e_{x_3} = 0$, every edge hits $b \implies d_{x_3} \le 1 \implies x_3 \in B_{\mathrm{ok}}$ and $g(x_3) \le 4$; if $e_c \le 1$ then $e_c + g(b) \le 1 + g(x_3) \le 5$; if $e_c \ge 2$ then $c \in B_{\mathrm{ok}} \implies d_c + c_c \le 1$ and $e_{x_3} = 0 < e_c$ forces $d_{x_3} + c_{x_3} < d_c + c_c \le 1 \implies g(x_3) = 0$, contradicting $0 \le g(c) < g(b) \le g(x_3)$.
    - *Ordering (iii) ($g(c) < g(a) \le g(b)$):* Every $x \in N \cap B$ has $e_x \ge 1$ (else $x \in B_{\mathrm{ok}} \implies g(a) \le d_x + c_x \le d_c + c_c \le g(c)$). At $d_c = 1$: $|N \setminus B| \in \{2, 1\}$ gives $|E| \ge 4$ or ($|E| \ge 3 \implies e = 0$), both impossible; so $N \subseteq B$, $e_a, e_b \ge 1 \implies |E| = 1, d_a = d_b = 0, e_a = e_b = 1, e_c = 0 \implies a \in B_{\mathrm{ok}} \implies c_a \le 1 + c_c \implies g(a) + g(b) \le d_c + c_c + 5$. At $d_c = 0$: $|E| = 4 - |B|$ and $e = |B| - 1$; $|B| \in \{2, 3\}$ contradict degree counts on the 3-vertex set $N$; so $|B| = 4, |E| = 0, e = 3, e_c = 0, e_x = 1\;(x \in N) \implies a \in B_{\mathrm{ok}} \implies c_a \le c_c \implies g(a) + g(b) \le c_c + 5 = d_c + c_c + 5$. **100% EXHAUSTIVE AND SOUND.**
- **Theorem C15 (`case_U_eq_4_d8`, `L387–395`):** Outcome (1) fires `P3_plus_u_C6` ($\ge 2, \ge 2$ at $\Delta \ge 8$); Outcome (2) fires `LD3.u4_triple_inter_bound` + `LD3.P3_weak_C6` ($\ge 1, \ge 2, \ge 3$ at $\Delta \ge 8$, matching `CommonC6.lean:46` argument order verbatim). **SOUND.**

### 4.2 Independent Exact Pure-Python Verification (`/tmp/ld8crit/test_p8c.py`)
- Executed under `ulimit -v 1200000`, `nice -n 19`, `timeout 300`, pure Python (**zero SAT**):
  - **Proposition C13 (`P9-C`):** All `15,360` labeled $(G[U], e, c)$ tuples across all $64$ graphs, testing **every** tie-breaking $(c, a, b)$ (`30,624` evaluations): `min |B| = 3`, `max e_c = 0`, `max(M_a + M_b - d_c - c_c) = 4`, `0` Ordering (iii) hits, **`0` failures**.
  - **Lemma C14 (`P8-C`):** All `56,320` labeled $(G[U], e, c)$ tuples across all $64$ graphs (`|B| = 1`: `1,024`; `|B| ≥ 2`: `55,296`), testing **every** tie-breaking $(c, a, b)$ (`96,504` evaluations) and every intermediate assertion (key equivalence, `Bok ≠ ∅`, Ordering (ii) `e_c + g(b) ≤ 5`, Ordering (iii) exact collapse to `(d_c, m, |B|) ∈ {(0, 0, 4): 96, (1, 1, 4): 144}`): **`0` failures**.

---

## 5. Barrier 4 (`P8-D`, `PROOF_1C_D8.md` §5): Line-by-Line Audit & Exact Brute Force

### 5.1 Line-by-Line Mathematical Audit (Lemmas C16–C17, Theorem C18)
- **Lemma C16 (`u5_compl_nbr_sum_bound_exact`, `L409–418`):** Checked directly against verified `LD10/CaseU5_SumBound.lean:79–193`: omitting the relaxation `hRR_le` and using the exact disjoint-union equality `(∑ x ∈ N, ex x) + ex c + (∑ r ∈ R, ex r) = ∑ x ∈ U, ex x` produces the exact division-free inequality `2 * ∑_{x ∈ N} f(x) + 2 e_c + 2 ∑_{r ∈ R} e_r + nonEdgeCount G N N + 2 ≤ 8 |N| + nonEdgeCount G R R`. **SOUND.**
- **Lemma C17 (`u5_algebraic_d8`, Zero-Enumeration Core for $|U| = 5, \Delta \ge 8$, `L424–492`):**
  - *Case 1 ($|B| = 1$, `L432–439`):* Every $x \in N$ has $\bar{d}_x = 1, d_x = 3$ with unique non-neighbor $c$, so any $w \in U \setminus \{c, a, b\}$ (2 choices exist) gives $aw, wb \in E(G)$ and $ca, cb \notin E(G)$. From $2m_G \le |N| + 4$, all three $|N| \in \{2, 3, 4\}$ give $\max(f(c), f(a)) \le 4 \le 5$ and $\max(f(c), f(b)) \le 5 \le 6$ (valid even for $\Delta \ge 7$!). **SOUND.**
  - *Case 2 ($|B| \ge 2$, `L441–492`):* Minimizer $c \in B$ of $e_c$ satisfies $e_c \le 1$ via $m_G \le 2|B|$ (checked across all $|B| \in \{2, 3, 4, 5\}$: $\binom{|B|}{2} + (5 - |B|) \in \{4, 5, 7, 10\} \le 2|B|$). Assuming both `(P3W)` and `(P3U)` fail globally gives $M_a + M_b \ge d_c + 6$:
    - *Subcase 2.1 ($|N| = 4, d_c = 0, R = \emptyset$):* Eliminates $f(a) < f(c)$ (`e_c ≤ 1`), derives tight bounds $f(c) \le 1$, $f(a) \in \{2, 3\}$, $f(b), f(x_3) \in \{3, 4\}$, $f(x_4) \le 6$. Any $P_3$ $(u, w, v)$ in $G[N]$ has $\min(f(u), f(v)) \le 4 \le 5$ and $\max(f(u), f(v)) \le 6$, firing `(P3U)` at $c$. Thus every $w \in N$ has $d_w \le 1$, giving $\sum_{x \in N} d_x \le 4$ and $\sum_{x \in N} f(x) \le 11$ (in Lean, cleanly division-free via $2\sum_{x \in N} f(x) \le (\sum_{x \in N} d_x) + 18 \le 22$), contradicting $2(f(a) + f(b)) \ge 12$. **SOUND.**
    - *Subcase 2.2 ($|N| = 3, d_c = 1, R = \{r\}$):* Eliminates $f(a) < f(c)$ (noting at $e_c = 1$ that $f(a) = 0 \implies a \in B, e_a = 0 < e_c$, impossible). Then $f(a) + f(b) \ge 7 \implies f(b) \ge 4, f(x_3) \ge 4 \implies f(a) + f(b) + f(x_3) \ge 11$, forcing equality in Lemma C16: $f(a) = 3, f(b) = 4, f(x_3) = 4, e_c = e_r = 0$, and $|E_{\mathrm{in}}| = 0$ ($a x_3, x_3 b \in E(G)$), firing `(P3U)` at $(c, a, x_3, b)$. **SOUND.**
    - *Subcase 2.3 ($|N| = 2, d_c = 2, R = \{r_1, r_2\}$):*
      - *Ordering (i) ($f(b) < f(c) \le 3$):* $M_a + M_b \le 6 < 8$.
      - *Ordering (ii) ($f(c) \le f(a) \le f(b)$):* Forces exact equality $f(a) + f(b) = 8$, $e_c = e_{r_1} = e_{r_2} = 0$, $ab \in E(G)$, $r_1 r_2 \notin E(G)$, $f(a) \le 4, f(b) \le 6$. Failure of `(P3U)` at $(c, a, r_i, b)$ forces neither $r_1$ nor $r_2$ adjacent to both $a$ and $b$, hence $r_1, r_2 \in B$ with $1 \le d_{r_i} = f(r_i) \le 2$. If $r_1 a \notin E(G)$ or $r_2 a \notin E(G)$, `(P3W)` fires at $r_1$ or $r_2$ ($\le 2 + 4 = 6 \le d_{r_i} + 5$); if both $r_1 a, r_2 a \in E(G)$, then $d_a = 3 \implies f(b) \le 5$, $r_1 b \notin E(G)$, $d_{r_1} = f(r_1) = f(r_2) = 2$, and `(P3W)` fires at $r_1$ with $\{r_2, b\}$ ($\le 2 + 5 = 7 = d_{r_1} + 5$).
      - *Ordering (iii) ($f(a) < f(c) \le f(b)$):* Forces $a \in B$, $e_c \le e_a$, $e_c + f(b) \ge 6$, $f(a) + e_{r_1} + e_{r_2} + |E_{\mathrm{in}}| \le 1 + |E_{\mathrm{out}}| \le 2$. Every single sub-branch ($e_c = 1$ with $f(a) \in \{1, 2\}$; $e_c = 0$ with $f(a) = 0$ or $f(a) = 1, (d_a, e_a) \in \{(0,1), (1,0)\}$ and $ab \in/\notin E(G)$) is exhaustive and fires `(P3W)` at $a \in B$ cleanly. *(Observation: the $e_c = 1$ sub-branches are actually vacuously impossible since they also yield $r_1 \in B$ with $e_{r_1} = 0 < e_c$, which can even save ~15 LOC in Lean; both ways are 100% sound.)* **100% EXHAUSTIVE AND SOUND.**
- **Theorem C18 (`case_U_eq_5_d8_of_del0` & `case_U_eq_5_d8`, `L498–508`):** Takes `|U| = 5` and `|E(H - U)| = 0` directly (enabling non-circular reuse by Theorem C11 on `ExtR3` covers); verified exact interface match with `LD3.step4_u5_accounting`, `LD3.case_U5_compl_maxdeg_le_one` (`6 ≤ Δ`), `LD3.u5_p3weak_trigger` (`7 ≤ Δ`), and Lemma C12 (`p3_plus_u_trigger`). **SOUND.**

### 5.2 Independent Exact Pure-Python Verification (`/tmp/ld8crit/test_p8d.py`)
- Executed under `ulimit -v 1200000`, `nice -n 19`, `timeout 300`, pure Python (**zero SAT**):
  - Verified Lemma C16 across all `1,025,920` $(G[U], e, c)$ triples on all $2^{10} = 1{,}024$ labeled 5-vertex graphs: `max(LHS - RHS) = 0`, **`0` violations**.
  - Verified every single branch and intermediate assertion of Lemma C17 across all `205,184` $(G[U], e)$ tuples (`B = ∅`: `100`, `|B| = 1`: `1,510`, `|B| ≥ 2`: `203,574`), testing **every** min-$e_c$ tie-breaking choice $c \in B$ AND **every** two-min $(a, b)$ pair (`703,920` evaluations) plus `u5_p3weak_trigger` / `p3_plus_u_trigger` arithmetic at $\Delta = 8$: **`0` failures**.

---

## 6. Sharpness Audit at $\Delta = 8$ and $\Delta = 9$ (Hairy $K_5$)

Independently verified both analytically (`PROOF_1C_D8.md` §1.2, `LD10/Sanity.lean:20–261` where `hairyK5Delta_degree_core` already takes `hΔ : 5 ≤ Δ`) and computationally via `/tmp/ld8crit/test_sharpness_d8_d9.py` (exact simple-graph check, exact exhaustive 6-cycle search, exact line-graph BFS across all $m \times m$ edge pairs):
- **$\Delta = 8$ (`hairyK5Delta 8`):** $|V| = 5(8 - 3) = 25$ ($5$ core vertices `0..4` of degree $8$, $20$ pendant leaves `5..24` of degree $1$), exact $\Delta(H_{3,8}) = 8$, exhaustively $C_6$-free (`has_C6 = False`), strong clique $S = E(H_{3,8})$ of size $\binom{5}{2} + 5 \cdot 4 = \mathbf{30} = 5(8) - 10$ with exact line-graph diameter $\max \operatorname{dist}_L = 2$ across all $30 \times 30 = 900$ pairs.
- **$\Delta = 9$ (`hairyK5Delta 9`):** $|V| = 5(9 - 3) = 30$ ($5$ core vertices `0..4` of degree $9$, $25$ pendant leaves `5..29` of degree $1$), exact $\Delta(H_{3,9}) = 9$, exhaustively $C_6$-free (`has_C6 = False`), strong clique $S = E(H_{3,9})$ of size $\binom{5}{2} + 5 \cdot 5 = \mathbf{35} = 5(9) - 10$ with exact line-graph diameter $\max \operatorname{dist}_L = 2$ across all $35 \times 35 = 1{,}225$ pairs.
- **General $\Delta \ge 8$ (checked $\Delta \in \{5..12\}$):** Every proof step of `LD10/Sanity.lean:45–261` works verbatim after lowering `10 ≤ Δ` to `8 ≤ Δ` (`5 * (Δ - 3) ≥ 25`, `5 * Δ ≥ 40`, zero $\mathbb{N}$-truncation).

---

## 7. Lean 4 Plan Audit (`PLAN_1C.md`)

### 7.1 Direct `rg` / `read_file` Verification of Cited Mathlib, `CCKP43`, `LD3`, and `LD10` Declarations

Every newly cited Mathlib declaration and every cited upstream `CCKP43`, `LD3`, and `LD10` declaration in `PLAN_1C.md` was checked directly against `/workspace/conjectures/formal-conjectures/.lake/packages/mathlib/Mathlib/` (commit `0df444a3`, Lean `v4.33.1`) and the read-only source trees (`STRC6/cckp43/src/CCKP43/`, `STRC6/ld3/src/LD3/`, `STRC6/ld10/src/LD10/`):

#### Pinned Mathlib Declarations Cited Beyond `LD10`
| Declaration | Verified `Mathlib/...` `file:line` | Type Matches Plan Usage? |
|---|---|---|
| `SimpleGraph.Preconnected.exists_isPath` | `Combinatorics/SimpleGraph/Connectivity/Connected.lean:304` | Exact (`h.exists_isPath u v : ∃ p : G.Walk u v, p.IsPath`) |
| `SimpleGraph.ConnectedComponent.maximal_connected_induce_supp` | `Combinatorics/SimpleGraph/Connectivity/Connected.lean:691` | Exact (`.1 : (G.induce C.supp).Connected`) |
| `SimpleGraph.Preconnected.exists_adj_of_nontrivial` | `Combinatorics/SimpleGraph/Connectivity/Connected.lean:746` | Exact (`[Nontrivial V] → G.Preconnected → (v : V) → ∃ u, G.Adj v u`) |
| `SimpleGraph.Walk.toPath` | `Combinatorics/SimpleGraph/Paths.lean:866` | Exact (`p : G.Walk u v → G.Path u v`) |
| `Finset.card_biUnion` | `Algebra/BigOperators/Group/Finset/Basic.lean:973` | Exact (`(s : Set ι).PairwiseDisjoint t → #(s.biUnion t) = ∑ u ∈ s, #(t u)`) |
| `Finset.card_erase_of_mem` / `Finset.erase_eq_of_notMem` | `Data/Finset/Card.lean:152`, `Data/Finset/Erase.lean:75` | Exact |
| `Finset.card_eq_one` / `card_eq_two` / `card_eq_three` / `card_eq_four` / `card_eq_succ` | `Data/Finset/Card.lean:680, 783, 789, 795, 776` | Exact |
| **`Finset.card_eq_five`** (`PLAN_1C.md:353`) | **NOT FOUND anywhere in pinned Mathlib (`0` matches)** | **FAIL — see `MAJOR-2`** |
| `Nat.choose_le_choose` | `Data/Nat/Choose/Basic.lean:351` (transitively imported via `LD3.Defs` / `SimpleGraph/Finite.lean`) | Exact |
| Plus all 23 Mathlib declarations verified in `ld10/CRITIQUE_1B.md §4.1` | Exact match | Exact |

#### Read-Only Verified `CCKP43`, `LD3`, and `LD10` Declarations (`36/36` Exact Match)
| Declaration | Verified Source `file:line` | Exact Signature / Compatibility Check |
|---|---|---|
| `CCKP43.IsStrongCliqueSet`, `strongAdj_iff_lineGraph_edist_le_two`, `list_to_isCycle`, `isCycle_exists_two_adj` | `CCKP43/Defs.lean:30, 79, 424, 511` | Exact match (`8/8` `HASHES.sha256` OK) |
| `LD3.IsC6Free`, `edgeInducedGraph`, `_le`, `_edgeFinset`, `_degree_le`, `matchingNumber_le_five` | `LD3/Defs.lean:22, 36, 42, 47, 57, 146` | Exact match (`10/10` `HASHES.sha256` OK) |
| `LD3.delGraph`, `compHalfSum`, `card_edgeFinset_delGraph_eq_sum_components`, `delGraph_edges_zero_of_compHalfSum_zero` | `LD3/TutteBergeEasy.lean:18, 23, 213, 279` | Exact match |
| `LD3.tutte_berge_exists` | `LD3/TutteBerge.lean:265` | Exact match |
| `LD3.K33_contains_C6`, `P3_weak_C6`, `step5_bipartite_C6_common_nbrs`, `card_inter_tri_bound`, `card_edgeFinset_add_induce_eq`, `card_edgeFinset_le_sum_deg_add_del` | `LD3/CommonC6.lean:17, 46, 124, 248, 262, 429` | Exact match |
| `LD3.k3_u4_accounting`, `u4_triple_inter_bound` | `LD3/CaseU4.lean:124, 271` | Exact match (`k3_u4_accounting` works for `C₀ = ∅`; `u4_triple_inter_bound` works for any `|U|`) |
| `LD3.complDegIn`, `degIn_add_complDegIn`, `step4_u5_accounting`, `case_U5_compl_maxdeg_le_one` (`6 ≤ Δ`), `u5_p3weak_trigger` (`7 ≤ Δ`) | `LD3/CaseU5_Accounting.lean:16, 19, 57, 208, 415` | Exact match |
| `LD10.exists_unique_comp_k3_or_le_two`, `case_U_eq_4_k3_killer` (`7 ≤ Δ`) | `LD10/CaseU4_K3.lean:263, 812` | Exact match (`6/6` `HASHES.sha256` OK) |
| `LD10.exists_two_min_image`, `nonEdgeCount`, `nonEdgeCount_comm`, `nonEdgeCount_union_left`, `nonEdgeCount_union_right`, `nonEdgeCount_self_le` | `LD10/CaseU5_SumBound.lean:17, 31, 34, 51, 57, 63` | Exact match |

### 7.2 Compliance Checklist Against Brief Requirements
- **Signature faithfulness (`LD8` vs `PROOF_1C_D8.md`):** Faithfully matches Lemmas `C1`–`C17` and Theorems `C6, C11, C15, C18`, Theorem 1C, EXCEPT: (a) `IsK4Pendant` and `IsK2Join3K1` in `ExtR3.lean` omit explicit `(H.induce (C₀ : Set V)).edgeFinset.card = 7` (`MAJOR-2`), and (b) S4 (`extR3_F1_nonvacuity`) in §1.2 is malformed and contradicts §3.2 (`MAJOR-3`).
- **`CCKP43`/`LD3`/`LD10` immutability:** Strictly enforced — zero edits to upstream packages; all new/forked code lives in `STRC6/ld8/src/LD8/` under new namespace `LD8`; `replay.sh` checks `HASHES.sha256` on all 3 upstream packages both pre- and post-build and checks all `7 + 10 + 6` upstream `.olean`s pre-flight.
- **Targeted imports & hygiene:** Zero `import Mathlib`, zero `import Mathlib.Tactic.*`, zero `interval_cases`, zero large-type `decide`, zero `native_decide`, zero `sorry`/`admit`/`axiom`/`set_option`/`local instance`/`#eval`, and Gate 2 covers comments/docstrings too.
- **`DecidableRel` / `DecidableEq` diamond discipline (`LD10/CRITIQUE_1B.md` `MAJOR-1`):** `LD8/Main.lean` replicates `LD10/Main.lean`'s `Nat.card` bridge cleanly outside `open scoped Classical`; `LD8/Sanity.lean` declares computable `DecidableRel` ONLY on `hairyK5Delta` and zero instances on `f1Witness6`, proving `hC₀` via `ext x; simp` (never `rfl`). **PASS.**
- **Module sizes & memory budget (`<= ~600 LOC, <= ~260 MB`):** **NEEDS UPFRONT SPLITS (`MAJOR-1`)** — `LD8/CaseU5_D8.lean` (and secondarily `CaseU4_D8.lean` / `ExtR3.lean`) is underestimated and risks breaching both `<= ~600 LOC` and `<= ~260 MB` unless Risk R1's splits are promoted upfront.
- **Headline statement purity & non-vacuity:** `c6free_strongClique_le_d8`, `c6free_strongClique_le_maxDegree_d8`, and `c6free_strongClique_le_fin_d8` match `LD10/Main.lean` verbatim with 100% pure Lean/Mathlib head symbols and caller's `[DecidableRel G.Adj]`; non-vacuity and sharpness are covered by `hairyK5Delta_sharp` (`∀ Δ ≥ 8`), `hairyK5Delta8_concrete` (`Fin 25, |C| = 30`), `hairyK5Delta9_concrete` (`Fin 30, |C| = 35`), `empty_graph_nonvacuity_d8` (`Fin 0`), and (once fixed per `MAJOR-3`) `extR3_F1_nonvacuity`.

---

## 8. Findings and Concrete Fixes

### BLOCKING Findings
*None (`0` BLOCKING findings). The entire human proof (`PROOF_1C_D8.md`) — including both `PDREV.md` fixes and the zero-enumeration algebraic resolutions for $|U| = 4$ and $|U| = 5$ — is 100% mathematically sound and independently verified by exact pure-Python brute force.*

### MAJOR Findings

#### `MAJOR-1`: `LD8/CaseU5_D8.lean` (and `CaseU4_D8.lean` / `ExtR3.lean`) Risk Breaching `<= ~600 LOC` / `<= ~260 MB` — Promote Upfront Splits
- **Location:** [PLAN_1C.md lines 14, 208–212, 244, 251–258, 322–332, 337–354, 370–382, 432](file:///workspace/research/STRC6/ld8/PLAN_1C.md#L251-L258).
- **Problem:**
  1. Calibrated directly against verified `LD10/CaseU5_Algebra_D10.lean` (`447 LOC`, **`246 MB`** peak, `LD10/BUILD_REPORT.md:19`), `PLAN_1C.md` significantly underestimates both `CaseU5_SumExact.lean` (realistically `~285–310 LOC`, not `160–200 LOC`) and especially `CaseU5_D8.lean` (`u5_case_B_card_ge_two_d8` alone packs `ex c ≤ 1` [`~85 LOC`], `nonEdgeCount` helpers [`~35 LOC`], Subcase 2.1 `|N|=4` [`~130 LOC`], Subcase 2.2 `|N|=3` [`~95 LOC`], and Subcase 2.3 `|N|=2` Ordering (ii) + (iii) [`~270–300 LOC`] into ONE `~540-LOC` monolithic lemma plus `case_U_eq_5_d8` [`~75 LOC`] = **`~660–720 LOC`**, likely peaking **`~270–310 MB`**, repeating `CRITIQUE_1B.md` `MAJOR-2`).
  2. `CaseU4_D8.lean` (`~460–540 LOC`) imports `LD10.CaseU4_K3` (`2.4 MB` `.olean`) alongside dense `u4_algebraic_d8` (`~340 LOC`), flirting with `~260 MB`, even though `u4_algebraic_d8` does not use `LD10.CaseU4_K3` at all!
  3. `ExtR3.lean` (combining `ExtR3Props`, Lemma C7, explicit `F₁`/`F₂` witnesses, AND Lemma C9 classification) realistically reaches `~560–660 LOC`, right on/above `600 LOC`.
  4. `PLAN_1C.md:14, 244, 258` states a `<= ~300 MB` target rather than the brief's `<= ~260 MB` ceiling.
- **Concrete Fix:** Promote Risk R1's splits upfront so EVERY module stays cleanly **`≤ ~420 LOC` and `≤ ~235 MB`**:
  1. **Split `CaseU5` into 3 modules:**
     - `LD8/CaseU5_SumExact.lean` (`~340–370 LOC`, `≤ 200 MB`): `u5_compl_nbr_sum_bound_exact`, `nonEdgeCount_eq_zero_iff`, `nonEdgeCount_pair`, shared `u5_min_ex_le_one_of_B_ge_two`, and `u5_case_B_card_one_p3u`.
     - `LD8/CaseU5_N43.lean` (`~230–270 LOC`, `≤ 205 MB`): `u5_case_B_ge2_N4` and `u5_case_B_ge2_N3`.
     - `LD8/CaseU5_D8.lean` (`~330–380 LOC`, `≤ 225 MB`): separate `u5_case_B_ge2_N2_ord2` and `u5_case_B_ge2_N2_ord3` (closing `e_c = 1` in 5 lines via `r₁ ∈ B, e_{r₁} = 0 < e_c`), `u5_case_B_card_ge_two_d8`, `case_U_eq_5_d8_of_del0`, `case_U_eq_5_d8`.
  2. **Split `CaseU4` into 2 modules:**
     - `LD8/CaseU4_Algebra_D8.lean` (`~330–380 LOC`, `≤ 210 MB`; imports ONLY `LD10.CaseU5_SumBound`, NOT `LD10.CaseU4_K3`!): `u4_algebraic_d8`.
     - `LD8/CaseU4_D8.lean` (`~140–170 LOC`, `≤ 190 MB`; imports `LD3.CaseU4`, `LD10.CaseU4_K3`, `LD8.CommonP3u`, `LD8.CaseU4_Algebra_D8`): `case_U_eq_4_d8`.
  3. **Split `ExtR3` into 2 modules:**
     - `LD8/ExtR3.lean` (`~320–360 LOC`, `≤ 215 MB`): `HasP4In`, `HasP5In`, `ExtR3Props`, `extR3_vertex_cover_criterion`, `extR3_F1_props`, `extR3_F2_props`.
     - `LD8/FiveVertGe7.lean` (`~230–270 LOC`, `≤ 210 MB`): `IsK4Pendant`, `IsK2Join3K1`, `ContainsF1`, `ContainsF2`, `classify_five_vert_ge7_edges`.
  4. Update the Module DAG and `replay.sh` `MODULES=(...)` accordingly (`13` small modules, all `≤ 420 LOC`, max peak `≤ ~240 MB`).

#### `MAJOR-2`: Non-Existent `Finset.card_eq_five` Cited in `ExtR3.lean` + Missing `edgeFinset.card = 7` in `IsK4Pendant` / `IsK2Join3K1`
- **Location:** [PLAN_1C.md lines 352–353, 362, 368](file:///workspace/research/STRC6/ld8/PLAN_1C.md#L352-L353).
- **Problem:**
  1. `PLAN_1C.md:353` relies on `Finset.card_eq_five`, which **does not exist** in pinned Mathlib `0df444a3` (`Mathlib/Data/Finset/Card.lean` stops at `card_eq_four` at line 795).
  2. `PLAN_1C.md:352` omits the exact definitions of `IsK4Pendant H C₀` and `IsK2Join3K1 H C₀`; downstream `CaseU3_D8.lean` (`L362, 368`) strictly requires `(H.induce (C₀ : Set V)).edgeFinset.card = 7` in both predicates (as proved in `PROOF_1C_D8.md:246–247`) to close both `Δ ≥ 9` and `Δ = 8`.
- **Concrete Fix:**
  1. Replace `Finset.card_eq_five` with `Finset.card_eq_succ` (`Card.lean:776`) + `Finset.card_eq_four` (`Card.lean:795`), or extract the witness vertices first and apply `Finset.card_eq_one`/`two`/`three` on `C₀ \ ...`.
  2. Explicitly include `(H.induce (C₀ : Set V)).edgeFinset.card = 7` inside `IsK4Pendant H C₀` and `IsK2Join3K1 H C₀`.

#### `MAJOR-3`: Malformed, Tautological, and Internally Inconsistent S4 (`extR3_F1_nonvacuity`) Specification in `PLAN_1C.md`
- **Location:** [PLAN_1C.md lines 152–161, 392, 433](file:///workspace/research/STRC6/ld8/PLAN_1C.md#L152-L161).
- **Problem:**
  1. §1.2 (`L155–158`) contains a `...` placeholder inside `edgeInducedGraph f1Witness f1WitnessEdges ...` (cannot elaborate because `hS.1` lives in the second conjunct) and asserts `u ∈ Finset.univ ∨ w ∈ Finset.univ` on `Fin 5`, which is **tautologically true** without calling `extR3_vertex_cover_criterion`.
  2. §1.2 (`Fin 5`, `f1Witness`) directly contradicts `L161` and §3.2 (`L392`), which specify `f1Witness6 : SimpleGraph (Fin 6)` with `C₀ = {0, 1, 2, 3, 4}` and `(delGraph H C₀).edgeFinset.card = 0`.
  3. Risk R2 (`L433`) mentions `degree_lt_card_verts` for `f1Witness6` (leftover from `LD10/Sanity.lean` S4), even though `extR3_vertex_cover_criterion` does not take `hdeg`.
- **Concrete Fix:** Replace §1.2 `L152–158` with the clean `f1Witness6 : SimpleGraph (Fin 6)` statement inside `section ClassicalSanity; open scoped Classical` (with **zero `DecidableRel` instance declared** on `f1Witness6`):
  ```lean
  theorem extR3_F1_nonvacuity :
      IsC6Free f1Witness6 ∧
      ∃ hS : IsStrongCliqueSet f1Witness6 f1Witness6Edges,
        (delGraph (edgeInducedGraph f1Witness6 f1Witness6Edges hS.1)
          ({0, 1, 2, 3, 4} : Finset (Fin 6))).edgeFinset.card = 0
  ```
  proved explicitly via `LD8.extR3_F1_props` (with `hC₀` proved by `by ext x; simp`, avoiding the `DecidableEq (Fin 6)` diamond) and `LD8.extR3_vertex_cover_criterion` (optionally also conjoining `f1Witness6Edges.card ≤ 5 * 8 - 10` via `LD8.case_U_eq_5_d8_of_del0` + `degree_lt_card_verts`, matching Risk R2).

### MINOR Findings

#### `MINOR-1`: Overstated Equality Scope in `PROOF_1C_D8.md:200` Summary Bullet
- **Location:** [PROOF_1C_D8.md line 200](file:///workspace/research/STRC6/ld8/PROOF_1C_D8.md#L200).
- **Problem:** States `eNR_pdrev(d, r) == eNR_disj(d, r) == exact_SAT_max(d, r)` over "ALL $(d, r)$ with $d + r \le 10$"; exact equality holds for all $d \ge 2, r \ge 1$ (covering every Lemma C5 application, all having $d \ge 6$), while for $d \in \{0, 1\}$ or $r = 0$ the 3-way disjunction is strictly looser (still a valid upper bound).
- **Concrete Fix:** Clarify "$d \ge 2, r \ge 1$ with $d + r \le 10$" if updating prose; zero mathematical impact.

#### `MINOR-2`: "Mutually Exclusive / Exhaustive" Prose Nit in `PROOF_1C_D8.md:245`
- **Location:** [PROOF_1C_D8.md line 245](file:///workspace/research/STRC6/ld8/PROOF_1C_D8.md#L245).
- **Problem:** Lemma C9's prose says "four mutually exclusive / exhaustive cases", whereas Cases (3) ($F \supseteq F_1$) and (4) ($F \supseteq F_2$) overlap on 56 labeled 5-vertex graphs (e.g. $K_5$, $K_5 - e$).
- **Concrete Fix:** Read "four exhaustive cases" (disjunction is unaffected; zero mathematical impact).

#### `MINOR-3`: Subtraction-Free Polish in `CaseU_Le2_D8.lean:305` and Direct `neighborFinset` Typing in `P5Free.lean:296`
- **Location:** [PLAN_1C.md lines 296, 305](file:///workspace/research/STRC6/ld8/PLAN_1C.md#L296).
- **Problem:** `c6free_R_card_one_p3free` (`L305`) uses `N.card - 1 ≤ (F.neighborFinset r ∩ N).card`, and `c6free_neighbor_p5free` (`L296`) mixes `F.neighborSet v` with `(F.neighborFinset v : Set W)`.
- **Concrete Fix:** State `N.card ≤ (F.neighborFinset r ∩ N).card + 1` (pure addition, zero `ℕ`-subtraction) and `IsP5Free (F.induce (F.neighborFinset v : Set W))` directly.

#### `MINOR-4`: Missing `#print axioms` Lines in §1.1 `Main.lean` Block & Prefer Direct Walk Induction Over `List.findIdx`
- **Location:** [PLAN_1C.md lines 115, 291, 386, 435](file:///workspace/research/STRC6/ld8/PLAN_1C.md#L115).
- **Problem:** §1.1 (`L115`) omits the three `#print axioms` lines listed in §3.2 (`L386`, matching `LD10/Main.lean:93–95`), and `L291` mentions `List.findIdx` whereas Risk R4 (`L435`) recommends simpler direct induction on a `Walk`.
- **Concrete Fix:** Include the three `#print axioms` lines in `LD8/Main.lean` and use Risk R4's direct walk induction in `LD8/P5Free.lean`.

---

Verdict: READY-AFTER-FIXES
