# Independent Verification Report — STRC6 Part A (`H_k` vs. Conjecture 7 of arXiv:1903.06087)

**Date:** 2026-11-28  
**Role:** Independent verifier (fresh session; nothing trusted from `NOTES.md`, `PLAN.md`, or `PRIOR_WORK.md`; all primary sources, Lean builds, axiom checks, brute-force checks, and tamper tests reproduced from scratch).  
**Target snapshot:** [STRC6/partA_snapshot/](file:///workspace/research/STRC6/partA_snapshot) (`SHA256SUMS` verified 3/3 OK):
- [HkDisproof.lean](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean) — `c548051f544678ee3b65d95cdac8f4051dc736d1e8cba5ecd801cda808daa9ae` (1294 lines)
- [HkBridge.lean](file:///workspace/research/STRC6/partA_snapshot/HkBridge.lean) — `8d157232f5b41b2ad6843afc4efccf82fcdf39df002900ad138176afbf0af5e3` (337 lines)
- [NOTES.md](file:///workspace/research/STRC6/partA_snapshot/NOTES.md) — `c31b39040087669cdc07882fffaf2f62b6e74247fc1568d4ade60d214780d1a2` (94 lines)

---

## Verdict: **PASS-WITH-CONDITIONS**

- **Technical & formal verification of the frozen Lean snapshot:** **PASS** (no edits to `HkDisproof.lean` or `HkBridge.lean` required). Both files rebuild cleanly from source (`rc = 0`, 0 errors, 0 warnings), contain zero forbidden constructs, have exact expected axiom profiles (`[propext, Quot.sound]` or empty on all 20 theorems of `HkDisproof.lean`; `[propext, Classical.choice, Quot.sound]` on all 8 theorems of `HkBridge.lean`), use pure kernel `decide` (not `native_decide`) for `k = 3` and `k = 4`, pass an independent from-scratch brute-force checker for `k = 3..6`, and reject all 5 required tamper tests.
- **Conditions before making an external claim / publication:**
  1. **Verify the two non-accessible publisher Versions of Record (VoR) visually:** Direct retrieval of the Elsevier *Indagationes Mathematicae* VoR PDF (`10.1016/j.indag.2019.09.003`) was blocked by HTTP 403 Cloudflare (not bypassed), and the Wiley *Journal of Graph Theory* VoR PDF (`10.1002/jgt.22700`) is paywalled. While we verified arXiv `1903.06087v1`, the authors' HAL deposit `hal-04245515v1` (citing *Indag. Math.* 31(1), 2020, pp. 64–82), arXiv `2003.10139v1`, Wouter Cames van Batenburg's 2018 PhD thesis, Cranston's DS25 survey (v1–v4, through May 2026), Crossref update/errata metadata, and citing papers through Nov 2026, a human with institutional journal access should eyeball Conjecture 7 in the typeset *Indag. Math.* PDF and Conjecture 5 in the typeset *JGT* PDF before publication to confirm no proof-stage footnote or condition was added exclusively in the typeset VoR.
  2. **Honest scope statement (see §7):** State clearly that the meaningful disproof concerns the stated sharp hairy-clique boundary **$\Delta = 2k - 2$ for every $k \ge 3$** (which lies inside $\Delta \ge \max\{4, 2k - 2\}$ across all four primary sources), distinguish it explicitly from the trivial failures for $\Delta \le 2k - 3$ (already beaten by $K_{\Delta+1}$) and $k = 2, \Delta = 2$ ($C_5$, already noted in arXiv:2003.10139), and state explicitly that $\Delta \ge 2k - 1$ remains open.
  3. **Rename the family in external writeups:** In Cames van Batenburg's 2018 PhD thesis (p. 58), $H_k$ denotes the *hairy clique* on $k$ core vertices. Any external paper/note should use a non-colliding symbol (e.g., $X_k$).

---

## 1. Primary Sources Fetched & Verbatim Quotes (MANDATORY 1)

All accessible primary sources were fetched directly into `/tmp/strc6v/sources/` during this verification:

1. **CKP19 (`arXiv:1903.06087`):** Only `[v1]` exists on arXiv (submitted 14 Mar 2019; comment: `24 pages, 2 figures`). LaTeX source `strongclique_subm.tex` fetched via `https://arxiv.org/e-print/1903.06087`.
2. **CKP20 (published *Indagationes Mathematicae*, 31(1):64–82, Feb 2020, DOI `10.1016/j.indag.2019.09.003`):** ScienceDirect PDF URL returned HTTP `403` (Cloudflare; not bypassed). We fetched the authors' HAL open-access deposit `https://hal.science/hal-04245515v1/document` (submitted 12 Jan 2024; cites *Indag. Math.* 2020, 31(1), pp. 64–82; PDF compiled Nov 25, 2021 bearing `arXiv:1903.06087v1`). Its Abstract, Section 1, Conjecture 7, Theorem 8, and Notational conventions are verbatim identical to `1903.06087v1`.
3. **CCKP20 (`arXiv:2003.10139`):** Only `[v1]` exists on arXiv (submitted 23 Mar 2020; comment: `15 pages, 7 figures`). LaTeX source `Main_2020_3_22.tex` fetched via `https://arxiv.org/e-print/2003.10139`. Published as *The strong clique index of a graph with forbidden cycles*, *Journal of Graph Theory* 98(2):326–341, 2021, DOI `10.1002/jgt.22700` (closed access).
4. **Cranston DS25 (`arXiv:2210.05915`, versions v1–v4):** All four versions fetched (`v1`..`v4`). Latest `v4` (`squares-survey-new_E-JC-ver2a.tex`, May 29, 2026; EJC #DS25 Version 2 published Apr 14, 2026; v4 is minor revision correcting Section 5.4). Note: Conjecture `CvBKP-conj` was absent in `v1`/`v2` and added in `v3` (Apr 2026), unchanged in `v4`.
5. **Cames van Batenburg 2018 PhD Thesis:** *Cliques, Colours, Clusters*, Radboud University Nijmegen (defended 27 June 2018), fetched directly from `https://woutercvb.github.io/PhDThesisWcamesvanbatenburg.pdf` (137 pages).

### Verbatim Quotes from Primary Sources

- **Strong clique / $\omega'_2$ / $\omega_S$ / $\omega^s$:**
  - `1903.06087v1` Abstract (`strongclique_subm.tex:67`) & `hal-04245515v1` p. 1:
    > "Given a graph $G$, the *strong clique number* $\omega_2'(G)$ of $G$ is the cardinality of a largest collection of edges every pair of which are incident or connected by an edge in $G$."
  - `1903.06087v1` Section 1 (`strongclique_subm.tex:121-122`):
    > "In particular, a *strong clique* of $G$ is a set of edges every pair of which are incident or connected by an edge in $G$; the *strong clique number* $\omega_2'(G)$ of $G$ is the size of a largest such set."
  - `1903.06087v1` Notational conventions (`strongclique_subm.tex:211-213`):
    > "The distance between two edges is their distance in $L(G)$. ... The square $G^2$ of $G$ is formed from $G$ by adding an edge for every pair of vertices that are at distance $2$. Note $\omega_2'(G)=\omega(L(G)^2)$ and $\chi_2'(G)=\chi(L(G)^2)$ where $\omega$ denotes the clique number and $\chi$ the chromatic number."
  - `2003.10139v1` Section 1 (`Main_2020_3_22.tex:84, 143-144`):
    > "The *distance* between two edges $e_1$ and $e_2$ of $G$ is the distance between the two vertices corresponding to $e_1$ and $e_2$ in the line graph of $G$."
    > "Given a graph $G$, a *strong clique* of $G$ is a set $S$ of edges such that every pair of edges in $S$ has distance at most $2$ in $G$. The *strong clique number* of $G$, denoted $\omega_S(G)$, is the size of a maximum strong clique of $G$."
  - `2210.05915v4` (`squares-survey-new_E-JC-ver2a.tex:1796`):
    > "We write $\omega^s(G)$ for the clique number of the square of the line graph of $G$."
  - PhD Thesis 2018 (Ch. 4, p. 55 & p. 56):
    > "there are at most $\Delta^2$ edges in any set of edges every pair of which is either incident or connected by an edge, i.e. the graph has strong clique number at most $\Delta^2$."
    > "Instead of $\chi(L(G)^2)$ we investigate the strong clique number $\omega(L(G)^2)$, the clique number of the square of the line graph."

- **Graph class (simple? finite? connected?):**
  - `1903.06087v1` Notational conventions (`strongclique_subm.tex:193-197, 208`):
    > "Let $G$ be a graph or multigraph. $V(G)$ denotes its vertex set. $E(G)$ denotes its edge set. $L(G)$ denotes its line graph. We write $|G|$ for $|V(G)|$ and $e(G)$ for $|E(G)|=|L(G)|$."
    > "The degree $\deg_G(v)$ of $v$ is $|I_G(\{v\})|$ (and so $\deg_G(v)=|N_G(v)|$ if $G$ is a simple graph)."
    (Simple finite graphs are standard whenever "graph" rather than "multigraph" is written; multigraphs are specified explicitly in Lemma 12 / Theorem 4.1.6. Connectedness is NOT assumed in Conjecture 7 — and $H_k$ is connected anyway.)
  - `2003.10139v1` (`Main_2020_3_22.tex:81`): standard finite simple graphs ("Given a graph $G$, let $V(G)$, $E(G)$, and $\Delta(G)$ denote its vertex set, edge set, and maximum degree, respectively."); connectedness not assumed.
  - `2210.05915v4` (`squares-survey-new_E-JC-ver2a.tex:167-168`): "We assume standard graph theory terminology, as in Diestel, West, and Bondy & Murty." (Finite simple graphs; connectedness not assumed.)

- **"$C_{2k}$-free": subgraph or induced?**
  - `1903.06087v1` Section 1 (`strongclique_subm.tex:94`):
    > "The problem remains difficult if we restrict to a class defined by some forbidden set of subgraphs, say, cycles."
    (Confirmed throughout proofs, e.g. Claim `clm:even` at lines 507–513, where finding any $2k$-cycle subgraph without checking chords yields a contradiction.)
  - `2003.10139v1` Section 1 (`Main_2020_3_22.tex:83`):
    > "A graph $G$ is *$F$-free* for some graph $F$ if $G$ does not contain a subgraph isomorphic to $F$."
  - `2210.05915v4` (`squares-survey-new_E-JC-ver2a.tex:1806-1807`):
    > "(By *$H$-free*, here we forbid all copies of subgraph $H$, not necessarily induced.)"
  - PhD Thesis 2018 (Ch. 4.1.2, p. 57):
    > "We take another direction, focusing on how the strong clique number behaves if we exclude cycles or paths as a subgraph."
  - **Conclusion:** Unambiguously **subgraph-$C_{2k}$-free** in all four primary sources. (Moreover, subgraph-$C_{2k}$-freeness strictly implies induced-$C_{2k}$-freeness, so $H_k$ would also satisfy the induced reading.)

- **Maximum degree $\Delta$ (exact equality vs. at most $\Delta$):**
  - `1903.06087v1` (`strongclique_subm.tex:85, 148`): "($\Delta_G$ denotes the maximum degree of $G$.)" and "For a $C_{2k}$-free graph $G$ with $\Delta_G=\Delta$, $\omega_2'(G) \le (2k-1)(\Delta-k+1)$."
  - Note on monotonicity: For any fixed $k \ge 1$, the RHS $f_k(\Delta) = (2k-1)(\Delta - k + 1)$ is strictly increasing in $\Delta$ (slope $2k - 1 > 0$). Hence $\Delta(G) \le \Delta$ and $\Delta(G) = \Delta$ are equivalent over any upward-closed degree domain (and for a counterexample, proving $\Delta(H_k) = 2k - 2$ **exactly** refutes both readings simultaneously).

- **Conjecture statement, sharpness claim (hairy clique), and ranges on $k$ and $\Delta$:**
  - `1903.06087v1` (`strongclique_subm.tex:147-155`) & `hal-04245515v1` p. 3:
    > "**Conjecture 7.** For a $C_{2k}$-free graph $G$ with $\Delta_G=\Delta$, $\omega_2'(G) \le (2k-1)(\Delta-k+1)$."
    > "If true, this is sharp (for $\Delta\ge 2k-2$) by considering some clique on $2k-1$ vertices, to each vertex of which is attached $\Delta-2k+2$ pendant edges. We refer to this construction as a *hairy* clique of order $2k-1$."
    > "In support of Conjecture 7, we have the following three bounds. The first essentially settles the $k=2$ case." [Theorem 8(i): $\omega_2'(G) \le 3(\Delta-1)$ if $G$ is $C_4$-free, provided $\Delta \ge 4$; Theorem 8(ii): $k \ge 3$; Theorem 8(iii): $k \ge 2$.]
  - `2003.10139v1` (`Main_2020_3_22.tex:181-187`):
    > "**Conjecture 5** ([CKP20]). For a $C_{2k}$-free graph $G$ with $\Delta(G)\ge 1$, $\omega_S(G) \leq (2k-1)\Delta(G)-{2k-1\choose 2}$."
    > "If Conjecture 5 is true, then it is sharp as exhibited by the following graph $H$: attach $\Delta(H)-(2k-2)$ pendent edges to each vertex of a complete graph on $2k-1$ vertices. When $k=2$, however, Conjecture 5 is false, since a $5$-cycle is $C_4$-free and the entire graph is a strong clique with five edges. For other values of $k$, Conjecture 5 seems plausible."
    (Algebraic identity: $(2k-1)\Delta - \binom{2k-1}{2} = (2k-1)\Delta - (2k-1)(k-1) = (2k-1)(\Delta - k + 1)$.)
  - PhD Thesis 2018 (Ch. 4.1.2, p. 58):
    > "More generally, for an integer $k \ge 1$, we define the hairy clique $H_k$ as the graph consisting of a clique on $k$ vertices, each of which has $\Delta - k + 1$ neighbours of degree $1$ outside the clique. Note that all edges of $H_k$ are within distance two, so $\omega(L(H_k)^2) = |E(H_k)| = k(\Delta - \frac{k-1}{2})$."
    > "**Conjecture 4.1.8.** Let $k \ge 1$ be an integer. Let $G$ be a graph of maximum degree $\Delta \ge \max(4, k-1)$. Suppose that either $G$ is $P_{k+3}$-free, or $k+1$ is even and $G$ is $C_{k+1}$-free. Then $\omega(L(G)^2) \le \omega(L(H_k)^2) = k(\Delta - \frac{k-1}{2})$."
    (Re-indexing with $k_{\text{thesis}} = 2k - 1$: $k_{\text{thesis}} + 1 = 2k$ is even, $\Delta \ge \max(4, 2k - 2)$, $P_{k_{\text{thesis}}+3} = P_{2k+2}$, and the bound is $(2k-1)(\Delta - k + 1)$.)
  - `2210.05915v4` (`squares-survey-new_E-JC-ver2a.tex:1843-1848`):
    > "**Conjecture** ([CvBKP]). If $G$ is $C_{2k}$-free with $\Delta \ge \max\{4, 2k-2\}$, then $\omega^s(G) \le (2k-1)(\Delta - k + 1)$."
    > "If true, Conjecture `CvBKP-conj` is sharp: start with $K_{2k-1}$ and add $\Delta - 2k + 2$ pendant edges at each clique vertex."

---

## 2. Mandatory Correspondence Table

| Quoted source statement (verbatim, with location) | Lean definition / theorem in STRC6 (`name`, `file:line`, exact Lean text) | Faithful? (`yes`/`no`/`weaker`/`stronger`, with reasoning) | Does `H_k` satisfy it? (Lean theorem or independent check) |
|---|---|---|---|
| "For a $C_{2k}$-free graph $G$" (`1903.06087v1:148`; simple finite graph, cf. `:193-197, 208`; `2003.10139v1:81`; `2210.05915v4:167`) | `Hk : ℕ → SimpleGraph (Fin (4 * k - 4))`, [HkDisproof.lean:209-216](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L209-L216): `def Hk (k : ℕ) : SimpleGraph (Fin (4 * k - 4)) where Adj u v := hkAdjBool k u v = true; symm := ...; loopless := ...` | **yes** — Mathlib `SimpleGraph (Fin (4 * k - 4))` encodes a finite, undirected, loopless simple graph on `4k - 4` vertices (`≥ 8` for `k ≥ 3`, nonempty). Connectedness is not required by any source; `H_k` is connected anyway. | **yes** — `Hk k` is a `SimpleGraph (Fin (4 * k - 4))` in [HkDisproof.lean:209](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L209). Connectedness independently proved for all `k ≥ 3` in `/tmp/strc6v/audit/AuditCheck.lean` (`STRC6Audit.hk_connected`, `rc=0`) and Python (`k=3..6`). |
| "a *strong clique* of $G$ is a set of edges every pair of which are incident or connected by an edge in $G$" (`1903.06087v1:121`); "$\omega_2'(G) = \omega(L(G)^2)$" (`1903.06087v1:213`); "every pair of edges in $S$ has distance at most $2$ in the line graph of $G$" (`2003.10139v1:63, 143`) | `StrongAdj` ([HkDisproof.lean:29-30](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L29-L30)): `def StrongAdj {V : Type*} (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop := ∃ a b : V, a ∈ e₁ ∧ b ∈ e₂ ∧ (a = b ∨ G.Adj a b)`<br>`IsStrongClique` ([HkDisproof.lean:34-37](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L34-L37)): `structure IsStrongClique ... where card_ge : T ≤ C.card; subset_edges : ∀ e ∈ C.val, ∃ a b : V, e = s(a, b) ∧ G.Adj a b; pairwise_strong : ∀ e₁ ∈ C.val, ∀ e₂ ∈ C.val, StrongAdj G e₁ e₂`<br>Bridge: `strongAdj_iff_lineGraph_edist_le_two` ([HkBridge.lean:73-75](file:///workspace/research/STRC6/partA_snapshot/HkBridge.lean#L73-L75)): `StrongAdj G e₁.1 e₂.1 ↔ G.lineGraph.edist e₁ e₂ ≤ 2`<br>`IsStrongCliqueMathlib` & `isStrongClique_iff_mathlib` ([HkBridge.lean:144-153](file:///workspace/research/STRC6/partA_snapshot/HkBridge.lean#L144-L153)) | **yes** — `StrongAdj` is exact: `a = b` covers `e₁ = e₂` (dist 0) and shared endpoint / incident edges (dist 1 in `L(G)`), while `G.Adj a b` covers edges joined by an edge of `G` (dist ≤ 2 in `L(G)`). `HkBridge.lean` proves exact `↔` equivalence to Mathlib's `G.lineGraph.edist e₁ e₂ ≤ 2` (checked `#print SimpleGraph.lineGraph`: `Adj e₁ e₂ := e₁ ≠ e₂ ∧ (↑↑e₁ ∩ ↑↑e₂).Nonempty`). `C : Finset (Sym2 V)` deduplicates unordered edges and `subset_edges` forces `C ⊆ G.edgeSet`. | **yes** — `hk3_strongClique` ([HkDisproof.lean:583](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L583)), `hk4_strongClique` ([HkDisproof.lean:610](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L610)), `hk_strongClique` ([HkDisproof.lean:1042](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L1042)), `conj7_false_mathlib` ([HkBridge.lean:315-326](file:///workspace/research/STRC6/partA_snapshot/HkBridge.lean#L315-L326)). Full equality `(hkEdges k : Set _) = (Hk k).edgeSet` independently proved in `STRC6Audit.hkEdges_coe_eq_edgeSet` (`rc=0`) and checked for `k=3..6` in Python. |
| "$C_{2k}$-free" (`1903.06087v1:148`; subgraph sense: `1903.06087v1:94`, `2003.10139v1:83`, `2210.05915v4:1806`, Thesis p. 57) | `HasCycle` & `CycleFree` ([HkDisproof.lean:49-55](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L49-L55)): `def HasCycle {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop := 3 ≤ L ∧ ∃ f : Fin L → V, Function.Injective f ∧ ∀ i : Fin L, G.Adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ (Fin.pos i)⟩)`; `def CycleFree G L := ¬ HasCycle G L`<br>Bridge: `hasCycle_iff_exists_walk_isCycle` ([HkBridge.lean:237-238](file:///workspace/research/STRC6/partA_snapshot/HkBridge.lean#L237-L238)): `HasCycle G L ↔ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = L` | **yes** — Exact formalization of subgraph `C_L` containment (simple cycle of length `L ≥ 3`, chords permitted). Equivalence to Mathlib's `SimpleGraph.Walk.IsCycle` with `p.length = L` is proved in `HkBridge.lean`. Even under an induced-$C_{2k}$-free reading, subgraph-freeness is strictly **stronger**, so a subgraph-$C_{2k}$-free counterexample is automatically induced-$C_{2k}$-free. | **yes** — `hk3_c6_free` ([HkDisproof.lean:588](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L588)), `hk4_c8_free` ([HkDisproof.lean:615](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L615)), `hk_c2k_free` ([HkDisproof.lean:1233](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L1233)), stronger `hk_cge_free` for all `L ≥ 2k` ([HkDisproof.lean:1107](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L1107)), and `conj7_false_mathlib` ([HkBridge.lean:319](file:///workspace/research/STRC6/partA_snapshot/HkBridge.lean#L319)). Independently brute-force checked for `k=3..6` (plus $P_{2k+2}$-freeness for `k=3..5`). |
| "with $\Delta_G = \Delta$" (`1903.06087v1:148`; "maximum degree $\Delta \ge \max\{4, 2k-2\}$" in Thesis Conj. 4.1.8 & `2210.05915v4:1845`; sharpness "for $\Delta \ge 2k-2$" in `1903.06087v1:152`) | `finDeg` & `MaxDegreeLe` ([HkDisproof.lean:40-45](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L40-L45)): `def finDeg G v := ((List.finRange n).filter fun w => decide (G.Adj v w)).length`; `def MaxDegreeLe G Δ := ∀ v : Fin n, finDeg G v ≤ Δ`<br>Exact attainment in `conj7_false_all_k_ge_3` ([HkDisproof.lean:1264-1265](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L1264-L1265)): `MaxDegreeLe G (2 * k - 2) ∧ (∃ v, finDeg G v = 2 * k - 2)`<br>Mathlib exact equality: `hk_maxDegree_eq` ([HkBridge.lean:60](file:///workspace/research/STRC6/partA_snapshot/HkBridge.lean#L60)): `(Hk k).maxDegree = 2 * k - 2` (and in `conj7_false_mathlib` [HkBridge.lean:318](file:///workspace/research/STRC6/partA_snapshot/HkBridge.lean#L318)). | **yes** — `MaxDegreeLe G (2*k-2)` together with `∃ v, finDeg G v = 2*k-2` is exact maximum degree `Δ_G = 2k - 2`. `HkBridge.lean` proves `finDeg G v = G.degree v` and `(Hk k).maxDegree = 2 * k - 2` directly against Mathlib's `SimpleGraph.maxDegree`. Because `(2k-1)(Δ-k+1)` is strictly increasing in `Δ`, exact equality `Δ(H_k) = 2k - 2` refutes both `Δ_G = Δ` and `Δ_G ≤ Δ`. | **yes** — `hk3_maxDeg` + `hk3_deg_attained` ([HkDisproof.lean:575-578](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L575-L578)), `hk4_maxDeg` + `hk4_deg_attained` ([HkDisproof.lean:602-605](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L602-L605)), `hk_maxDeg` + `hk_deg_attained` ([HkDisproof.lean:993-1006](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L993-L1006)), `hk_maxDegree_eq` ([HkBridge.lean:60](file:///workspace/research/STRC6/partA_snapshot/HkBridge.lean#L60)). Independently verified exact `Δ = 2k - 2` for `k=3..6`. |
| Parameter range: $k \ge 3$, $\Delta = 2k - 2$ (inside $\Delta \ge \max\{4, 2k-2\}$ of Thesis Conj. 4.1.8 & DS25 `CvBKP-conj`, and $\Delta \ge 2k-2$ sharpness regime of `1903.06087v1:152`, and $\Delta \ge 1, k \neq 2$ of `2003.10139v1:182-187`) | `{k : ℕ} (hk : 3 ≤ k)` with `Δ := 2 * k - 2` in `conj7_false_all_k_ge_3` ([HkDisproof.lean:1261](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L1261)) and `conj7_false_mathlib` ([HkBridge.lean:315](file:///workspace/research/STRC6/partA_snapshot/HkBridge.lean#L315)). | **yes** — For `k ≥ 3`, `2k - 2 ≥ 4 = max(4, 2k - 2) ≥ 1`, so `H_k` satisfies the strictest degree hypothesis across all four primary sources. (Does not claim refutation for `Δ ≥ 2k - 1` or `k = 2`.) | **yes** — Satisfied by construction for every integer `k ≥ 3` (`4k - 4 ≥ 8`, `2k - 2 ≥ 4`). |
| Negation of conclusion: $\omega_2'(G) \le (2k-1)(\Delta - k + 1)$ (`1903.06087v1:148`, `2210.05915v4:1845`; equivalently $\omega_S(G) \le (2k-1)\Delta - \binom{2k-1}{2}$ in `2003.10139v1:182`, and $k_{\text{th}}(\Delta - \frac{k_{\text{th}}-1}{2})$ at $k_{\text{th}}=2k-1$ in Thesis Conj. 4.1.8) | `hk_refutes_conj7` ([HkDisproof.lean:1237-1240](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L1237-L1240)): `(hkEdges k).card = 2 * k ^ 2 - 3 * k + 2 ∧ (2 * k - 1) * ((2 * k - 2) - k + 1) = 2 * k ^ 2 - 3 * k + 1 ∧ (2 * k - 1) * ((2 * k - 2) - k + 1) < (hkEdges k).card`; used in `conj7_false_all_k_ge_3` ([HkDisproof.lean:1268](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L1268)) and `conj7_false_mathlib` ([HkBridge.lean:321](file:///workspace/research/STRC6/partA_snapshot/HkBridge.lean#L321)). | **yes** — Uses exact `Δ = 2 * k - 2`. Checked all `Nat` subtractions for `k ≥ 3`: `2*k ≥ 6 > 2`, `(2*k - 2) ≥ k + 1 > k`, `2*k^2 = 2k^2 ≥ 3k + 9 > 3k`. Zero `Nat` truncation/underflow artifacts: `(2k - 1) * ((2k - 2) - k + 1) = (2k - 1)(k - 1) = 2k^2 - 3k + 1` in both `ℕ` and `ℤ`. Since `C` is a strong clique in `G`, `ω'_2(G) ≥ C.card > (2k - 1)(Δ - k + 1)`. | **yes** — `hk3_refutes_conj7` (`10 < 11`), `hk4_refutes_conj7` (`21 < 22`), `hk_refutes_conj7` (`2k^2 - 3k + 1 < 2k^2 - 3k + 2`), `conj7_false_all_k_ge_3`, `conj7_false_mathlib`. Independently verified for `k = 3..6` (`11>10, 22>21, 37>36, 56>55`). |

---

## 3. Does Any Source Already Exclude `H_k`? (MANDATORY 2)

**Finding: NO.** None of the primary sources, later versions, errata, citing papers, author homepages, or Erdős Problems #149 discussions exclude `H_k` (for $k \ge 3$ at $\Delta = 2k - 2$), restrict the conjecture to $\Delta \ge 2k - 1$, add extra forbidden cycles to the conjecture, or note any counterexample at $\Delta = 2k - 2$.

Evidence checked directly:
1. **`arXiv:1903.06087` (version history & comments):** Only `[v1]` exists (`14 Mar 2019`; `24 pages, 2 figures`). No v2 or erratum comment. Conjecture 7 has no $\Delta$ lower bound and explicitly states sharpness "for $\Delta \ge 2k - 2$" via the hairy clique of order $2k - 1$. Only Theorem 8(i) ($k=2$, $C_4$-free) assumes $\Delta \ge 4$.
2. **Published *Indagationes Mathematicae* 31(1):64–82 (2020), DOI `10.1016/j.indag.2019.09.003`:**
   - Authors' HAL deposit `hal-04245515v1` (citing *Indag. Math.* 2020, 31(1), pp. 64–82) contains verbatim identical Conjecture 7 and sharpness claim for $\Delta \ge 2k - 2$.
   - Crossref API (`api.crossref.org/works/10.1016/j.indag.2019.09.003`): `relation: {}`, `update-to: None`, `updated-by: None`. Web search across Elsevier/Indag. Math. confirms **no published erratum or corrigendum**.
   - *(Note: Direct ScienceDirect PDF returned HTTP 403 Cloudflare and was not bypassed.)*
3. **`arXiv:2003.10139` & *Journal of Graph Theory* 98(2):326–341 (2021), DOI `10.1002/jgt.22700`:**
   - Only `[v1]` exists on arXiv (`23 Mar 2020`; `15 pages, 7 figures`).
   - Conjecture 5 (`Main_2020_3_22.tex:181-187`) adds $\Delta(G) \ge 1$ and explicitly flags only $k = 2$ via $C_5$ ($\Delta = 2$):
     > "When $k=2$, however, Conjecture 5 is false, since a $5$-cycle is $C_4$-free and the entire graph is a strong clique with five edges. For other values of $k$, Conjecture 5 seems plausible."
   - Does not mention $\Delta \le 2k - 3$ failures ($K_{\Delta+1}$) or any counterexample at $\Delta = 2k - 2$ ($k \ge 3$).
   - Crossref API (`api.crossref.org/works/10.1002/jgt.22700`): `relation: {}`, `update-to: None`, `updated-by: None`. No published corrigendum/erratum in *JGT*.
4. **Cames van Batenburg 2018 PhD Thesis (*Cliques, Colours, Clusters*, Radboud Univ., Ch. 4.1.2, p. 58):**
   - Conjecture 4.1.8 explicitly restricts $\Delta \ge \max(4, k_{\text{thesis}} - 1)$. Setting $k_{\text{thesis}} = 2k - 1$ gives $\Delta \ge \max(4, 2k - 2)$, which **still includes $\Delta = 2k - 2$ for every $k \ge 3$**!
   - Bonus observation: Conjecture 4.1.8 also covers $P_{k_{\text{thesis}}+3}$-free = $P_{2k+2}$-free graphs, and $H_k$ is *also* $P_{2k+2}$-free (verified by brute-force for $k = 3, 4, 5$; general reason: a path can use at most 2 leaves as endpoints, at most $2k - 2$ core vertices, and cannot use both twins $t_1, t_2$ as internal vertices since $N(t_1) = N(t_2) = \{u_0, u_1\}$ would force a 4-cycle, so every path has $\le 2k + 1$ vertices).
5. **Cranston's Dynamic Survey DS25 (`arXiv:2210.05915`, v1–v4; v4 dated May 29, 2026):**
   - `v1` and `v2` did not include Conjecture 7. `v3` (EJC Version 2, Apr 2026) added Conjecture `CvBKP-conj` with explicit hypothesis $\Delta \ge \max\{4, 2k - 2\}$, unchanged in `v4` (May 2026). That domain **still includes $\Delta = 2k - 2$ for every $k \ge 3$**! (In the concluding open-problems list at line 3088, it is still listed as open.)
6. **Authors' homepages, citing papers (OpenAlex through Nov 2026), and Erdős Problems #149:**
   - Wouter Cames van Batenburg's homepage (`https://woutercvb.github.io/`, actively updated through Nov 2026) lists *Strong cliques and forbidden cycles* linking directly to `arXiv:1903.06087` with no erratum or caveat.
   - Ilkyoo Choi's publications page (`https://sites.google.com/view/ilkyoochoi/publications`) lists *The strong clique index of a graph with forbidden cycles* (JGT 2021) with no erratum or caveat.
   - OpenAlex citing papers of `10.1016/j.indag.2019.09.003` (10 works) and `10.1002/jgt.22700` (2 works), including all 2026 preprints (`2607.02698`, `2607.17421`, `2608.03965`, `2611.10883`) and `2103.11898` / `10.1137/21m1406970` / `10.1016/j.ejc.2022.103507`, were inspected (LaTeX grepped for all open-access arXiv papers; metadata/abstracts checked for closed-access papers): none report a counterexample to Conjecture 7 or restrict it past $\Delta \ge 2k - 2$.
   - `https://www.erdosproblems.com/149` and `https://www.erdosproblems.com/forum/thread/149` (last edited 10 April 2026, including a comment by Wouter CvB on 14 Sep 2025): mentions CKP20 only for triangle-free and $C_5$-free results; zero discussion of Conjecture 7 or $C_{2k}$-free counterexamples.

---

## 4. Lean Verification Results (§3 of Brief)

### 4.1 Clean Rebuild from Frozen Snapshot Copies
Copied `partA_snapshot/HkDisproof.lean` and `partA_snapshot/HkBridge.lean` into `/tmp/strc6v/build/` and compiled sequentially via `/workspace/research/STRC6/run_low.sh` with Lean `4.33.1`, `-j1 -M 3000`, and `LEAN_PATH` containing `/tmp/strc6v/build` (confirmed `BASE_LP` does NOT contain `STRC6`):
- `HkDisproof.lean` → `HkDisproof.olean`: **`RC_HKDISPROOF = 0`** (0 errors, 0 warnings)
- `HkBridge.lean` → `HkBridge.olean`: **`RC_HKBRIDGE = 0`** (0 errors, 0 warnings)

### 4.2 Exact `#print axioms` Profile (Every Top Theorem)

**`HkDisproof.lean`** (target `[propext, Quot.sound]` — **MET ON ALL 20 THEOREMS**, zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`):
- Empty axioms (`does not depend on any axioms`): `STRC6.hk3_deg_attained`, `STRC6.hk4_deg_attained`.
- Strictly `[propext, Quot.sound]`: `STRC6.hk_card_edges`, `STRC6.hk3_card_edges`, `STRC6.hk3_maxDeg`, `STRC6.hk3_strongClique`, `STRC6.hk3_c6_free`, `STRC6.hk3_refutes_conj7`, `STRC6.hk4_card_edges`, `STRC6.hk4_maxDeg`, `STRC6.hk4_strongClique`, `STRC6.hk4_c8_free`, `STRC6.hk4_refutes_conj7`, `STRC6.hk_maxDeg`, `STRC6.hk_deg_attained`, `STRC6.hk_strongClique`, `STRC6.hk_c2k_free`, `STRC6.hk_cge_free`, `STRC6.hk_refutes_conj7`, `STRC6.conj7_false_all_k_ge_3`.

**`HkBridge.lean`** (standard Mathlib profile, zero `sorryAx`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`):
- `[propext, Classical.choice, Quot.sound]`: `STRC6.finDeg_eq_degree`, `STRC6.maxDegreeLe_iff_forall_degree_le`, `STRC6.maxDegreeLe_iff_maxDegree_le`, `STRC6.hk_maxDegree_eq`, `STRC6.strongAdj_iff_lineGraph_edist_le_two`, `STRC6.isStrongClique_iff_mathlib`, `STRC6.hasCycle_iff_exists_walk_isCycle`, `STRC6.conj7_false_mathlib`.

### 4.3 Forbidden-Construct Scan & Kernel `decide` Check
- Scanned both snapshot files for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `ofReduceBool`, `Lean.trustCompiler`, `debug.*`, `sorryAx`, `partial`, `noncomputable`, `local instance`, and `Classical.choice`.
- **Result:** **0 occurrences in executable code.** All matches were inside docstrings/comments (`HkDisproof.lean` lines 11, 57, 276, 1260; `HkBridge.lean` line 9).
- **`k = 3` and `k = 4` concrete certificates** ([HkDisproof.lean:568-620](file:///workspace/research/STRC6/partA_snapshot/HkDisproof.lean#L568-L620)): All use pure kernel `decide` (confirmed both syntactically and by the absence of `Lean.ofReduceBool` / `Lean.trustCompiler` in `#print axioms`).

### 4.4 Vacuity & Edge-Set Audit
Independently audited via `/tmp/strc6v/audit/AuditCheck.lean` (`RC_AUDIT = 0`, 0 errors, 0 warnings):
- **Satisfiability:** `conj7_false_all_k_ge_3` instantiated cleanly for `k = 3, 4, 5, 100`; `conj7_false_mathlib` instantiated for `k = 3`.
- **Vertex type:** `Fin (4 * k - 4)` has cardinality `4k - 4 ≥ 8` for `k ≥ 3` (nonempty, finite).
- **Exact edge-set equality:** Proved `STRC6Audit.hkEdges_coe_eq_edgeSet : ((hkEdges k : Finset _) : Set _) = (Hk k).edgeSet` for all `k : ℕ` (axioms `[propext, Classical.choice, Quot.sound]`), confirming `hkEdges k` is not merely a subset of `E(H_k)` but equals the entire edge set of `H_k`.
- **Connectedness:** Proved `STRC6Audit.hk_connected : 3 ≤ k → (Hk k).Connected` (axioms `[propext, Classical.choice, Quot.sound]`).
- **Mathlib definition audit:** Printed `SimpleGraph.lineGraph`, `SimpleGraph.Walk.IsCycle`, and `SimpleGraph.maxDegree` directly in Lean 4.33.1 and confirmed they match the standard graph-theoretic definitions.

---

## 5. Independent Brute-Force Recheck (`k = 3..6`) (§4 of Brief)

Wrote a completely independent from-scratch checker (`/tmp/strc6v/verify_hk_independent.py`, zero reuse of `check_Hk.py`) that builds $H_k$ directly from its mathematical description, cross-checks every pair $(a, b)$ against the exact piecewise `hkAdjBool` formula, verifies looplessness/symmetry/connectedness/degree distribution, checks all $\binom{|E|}{2}$ pairs of edges for distance $\le 2$ in $L(H_k)$, and runs an exhaustive backtracking simple-cycle search (plus an unpruned all-vertex DFS for $k = 3, 4$):

| $k$ | $\|V(H_k)\|$ | $\|E(H_k)\|$ | Exact $\Delta$ | Connected | Degree multiset | All edges strong clique? | $C_{2k}$-free? | Bound $(2k-1)(\Delta-k+1)$ | Margin | Extra cycle/path info |
|---:|---:|---:|---:|:---:|---|:---:|:---:|---:|---:|---|
| 3 | 8 | 11 | 4 | Yes | `{1:2, 2:2, 4:4}` | Yes | Yes | 10 | **+1** | has $C_5$; no $C_6, C_7, C_8$; $P_8$-free |
| 4 | 12 | 22 | 6 | Yes | `{1:4, 2:2, 6:6}` | Yes | Yes | 21 | **+1** | has $C_7$; no $C_8, C_9, C_{10}$; $P_{10}$-free |
| 5 | 16 | 37 | 8 | Yes | `{1:6, 2:2, 8:8}` | Yes | Yes | 36 | **+1** | has $C_9$; no $C_{10}, C_{11}, C_{12}$; $P_{12}$-free |
| 6 | 20 | 56 | 10 | Yes | `{1:8, 2:2, 10:10}` | Yes | Yes | 55 | **+1** | has $C_{11}$; no $C_{12}, C_{13}, C_{14}$ |

All four cases pass every assertion with `rc = 0`.

---

## 6. Tamper Tests (on Copies in `/tmp/strc6v/tamper/`) (§5 of Brief)

Every tamper test was executed on an isolated copy in `/tmp/strc6v/tamper/` (zero edits to workspace files). All 5 behaved as required:

| # | Tamper mutation | Expected | Observed `rc` & diagnostics | Status |
|---|---|---|---|---|
| 1 | **Remove twin edge** `(0, 2k - 2)` in `hkAdjOrd` (`t1`) | Must fail | `RC_t1 = 1`: `decide` proves `(hkPairsList 3).length = 11`, `finDeg (Hk 3) 0 = 4`, `11 ≤ (hkPairsList 3).length`, `10 < (hkPairsList 3).length`, and all corresponding `k = 4` goals **false**; `hk_card_edges`, `hk_strongClique`, `hk_refutes_conj7`, `conj7_false_all_k_ge_3` all fail. | **PASS** |
| 2 | **Add edge `uv = (0, 1)`** in `hkAdjOrd` (`t2`) | Must fail | `RC_t2 = 1`: `decide` proves `hk3_maxDeg_bool` (`∀ v, deg ≤ 4`), `hk3_deg_attained` (`deg 0 = 4`), `hk3_card_edges`, `hk4_maxDeg_bool`, `hk4_deg_attained`, `hk4_card_edges` **false**; `hk_maxDeg`, `hk_card_edges`, `conj7_false_all_k_ge_3` all fail. | **PASS** |
| 3 | **Change bound to `≤`** (`C.card ≤ (2k-1)(Δ-k+1)`) (`t3`) | Must fail | `RC_t3 = 1`: `decide` proves `(hkPairsList 3).length ≤ (2*3-1)*(2*3-2-3+1)` **false** (`L593`); `omega` rejects general `hk_refutes_conj7` (`L1257`); `conj7_false_all_k_ge_3` fails. | **PASS** |
| 4 | **Insert `sorry`** in `hk_c2k_free` (`t4`) | `sorryAx` must show | Warning `L1233: declaration uses 'sorry'`; `#print axioms` prints `'STRC6.hk_c2k_free' depends on axioms: [sorryAx]` and `'STRC6.conj7_false_all_k_ge_3' depends on axioms: [propext, sorryAx, Quot.sound]`. | **PASS** |
| 5 | **Weaken strong-clique definition** (`StrongAdj` weakened to distance $\le 3$ in `L(G)`) (`t5` & `t5b`) | Must fail | **5a** (unmodified proofs): `RC_t5_disproof = 1` (`hk3_strongClique`, `hk_strongClique` fail). **5b** (cleanly weakened `StrongAdj` with `HkDisproof.lean` adapted so `RC_t5b_disproof = 0`): `HkBridge.lean` **immediately rejects it** with `RC_t5b_bridge = 1` at `strongAdj_iff_lineGraph_edist_le_two` (`L83, L136-137`), tainting `isStrongClique_iff_mathlib` and `conj7_false_mathlib`. | **PASS** |

---

## 7. Findings with Severity

| ID | Severity | Finding |
|---|---|---|
| F1 | **LOW (Pre-pub condition)** | **Publisher VoR PDFs not directly retrieved:** Elsevier *Indag. Math.* VoR (`10.1016/j.indag.2019.09.003`) returned HTTP 403 Cloudflare (not bypassed) and Wiley *JGT* VoR (`10.1002/jgt.22700`) is paywalled. All open-access primary versions (`1903.06087v1`, `hal-04245515v1`, `2003.10139v1`, 2018 PhD thesis, Cranston DS25 v1–v4) and Crossref errata records were verified directly; eyeball both typeset VoR PDFs before external submission. |
| F2 | **LOW (Pre-pub condition)** | **Notation collision with 2018 PhD thesis:** `HkDisproof.lean` names the counterexample family `Hk`, whereas Cames van Batenburg's 2018 PhD thesis (p. 58) uses `H_k` for the hairy clique. Already noted in `HkDisproof.lean:5-8` and `NOTES.md:26`; rename (e.g. `X_k`) in external writeups. |
| F3 | **INFO** | **Unstated-but-true bonus properties in snapshot:** `HkBridge.lean` proves `C ⊆ E(H_k)` (sufficient for $\omega'_2(H_k) \ge |C|$) and does not explicitly state `((hkEdges k : Finset _) : Set _) = (Hk k).edgeSet` or `(Hk k).Connected`. Both are true and were formally proved in `/tmp/strc6v/audit/AuditCheck.lean` (`rc = 0`). |
| F4 | **INFO** | **Minor typo in `partA_snapshot/NOTES.md:18`:** States `run_low.sh` runs `nice -n 19 ionice -c 3`, whereas `run_low.sh:16` invokes `nice -n 19` without `ionice`. Cosmetic only; zero impact on verification. |

---

## 8. Exact Scope of What May Be Claimed & How to State It Honestly

### What is rigorously proved (and may be claimed)
For every integer $k \ge 3$, there exists a finite, simple, connected, subgraph-$C_{2k}$-free graph $X_k$ (named `Hk k` in the snapshot) on $4k - 4$ vertices with **exact maximum degree $\Delta(X_k) = 2k - 2$** such that all $2k^2 - 3k + 2$ edges of $X_k$ form a strong clique (pairwise distance $\le 2$ in $L(X_k)$). Consequently,
$$\omega'_2(X_k) = 2k^2 - 3k + 2 = (2k - 1)(\Delta - k + 1) + 1 > (2k - 1)(\Delta - k + 1) = (2k - 1)\Delta - \binom{2k - 1}{2}.$$
This disproves, at the **boundary $\Delta = 2k - 2$ of the stated sharp hairy-clique regime** for every $k \ge 3$:
- Conjecture 7 of Cames van Batenburg–Kang–Pirot (`arXiv:1903.06087v1` / HAL `hal-04245515v1`, *Indag. Math.* 2020),
- Conjecture 5 of Cho–Choi–Kim–Park (`arXiv:2003.10139v1`, *JGT* 2021),
- Conjecture 4.1.8 of Cames van Batenburg's 2018 PhD thesis (for odd $k_{\text{thesis}} = 2k - 1 \ge 5$, in both its $C_{2k}$-free and $P_{2k+2}$-free branches), and
- Conjecture `CvBKP-conj` of Cranston's Dynamic Survey DS25 (`arXiv:2210.05915` v3/v4, Apr/May 2026), whose explicit hypothesis $\Delta \ge \max\{4, 2k - 2\}$ includes $\Delta = 2k - 2$ for every $k \ge 3$.

### Crucial honesty caveats (what must NOT be overstated)
1. **Literal $\Delta \ge 1$ fails trivially at $\Delta \le 2k - 3$:** For every $k \ge 2$ and every $1 \le \Delta \le 2k - 3$, the complete graph $K_{\Delta+1}$ has $\Delta + 1 < 2k$ vertices (hence is trivially $C_{2k}$-free) and satisfies
   $$\omega'_2(K_{\Delta+1}) = \binom{\Delta + 1}{2} = (2k - 1)(\Delta - k + 1) + \binom{2k - 1 - \Delta}{2} > (2k - 1)(\Delta - k + 1)$$
   (and for $\Delta \le k - 1$, the conjectured bound is even $\le 0$). Likewise, at $k = 2, \Delta = 2$, $C_5$ already gives $5 > 3$ (explicitly noted by Cho–Choi–Kim–Park 2020). Claiming a refutation of the literal $\Delta \ge 1$ text without distinguishing these trivial small-$\Delta$ regimes would be misleading; the genuine significance of $X_k$ is that it beats the conjectured bound **at $\Delta = 2k - 2$**, where $K_{2k-1}$ (the $0$-hair hairy clique) only achieves equality and where both the 2018 thesis and 2026 DS25 survey explicitly set the start of the conjecture's range $\Delta \ge \max\{4, 2k - 2\}$.
2. **$\Delta \ge 2k - 1$ is NOT refuted by Part A:** Part A proves a counterexample only at $\Delta = 2k - 2$ (margin $+1$). The natural extension of $X_k$ to higher $\Delta$ cannot preserve the $+1$ margin (adding leaves to both $u_0$ and $u_1$ creates distance-3 edge pairs because $u_0 u_1 \notin E(X_k)$; adding extra twins plus leaves on $W$ has slope $2 + (2k - 4) = 2k - 2 < 2k - 1$). Whether Conjecture 7 holds for $\Delta \ge 2k - 1$ (or for all sufficiently large $\Delta$) remains outside the scope of Part A.

---

## 9. Reproduce Commands

```bash
# 1. Verify frozen snapshot SHA-256 checksums
cd /workspace/research/STRC6 && sha256sum -c partA_snapshot/SHA256SUMS

# 2. Rebuild HkDisproof.lean and HkBridge.lean from copies in /tmp/strc6v/build
mkdir -p /tmp/strc6v/build
cp /workspace/research/STRC6/partA_snapshot/HkDisproof.lean /tmp/strc6v/build/
cp /workspace/research/STRC6/partA_snapshot/HkBridge.lean /tmp/strc6v/build/
LEAN_BIN=$(cd /workspace/conjectures/formal-conjectures && lake env which lean)
LP="$(cd /workspace/conjectures/formal-conjectures && lake env printenv LEAN_PATH):/tmp/strc6v/build"
/workspace/research/STRC6/run_low.sh 2000 env LEAN_PATH="$LP" "$LEAN_BIN" \
  -j1 -M 3000 -R /tmp/strc6v/build -o /tmp/strc6v/build/HkDisproof.olean \
  /tmp/strc6v/build/HkDisproof.lean
/workspace/research/STRC6/run_low.sh 2500 env LEAN_PATH="$LP" "$LEAN_BIN" \
  -j1 -M 3000 -R /tmp/strc6v/build -o /tmp/strc6v/build/HkBridge.olean \
  /tmp/strc6v/build/HkBridge.lean

# 3. Run independent edgeSet-equality, connectedness, and non-vacuity audit
/workspace/research/STRC6/run_low.sh 2500 env LEAN_PATH="$LP" "$LEAN_BIN" \
  -j1 -M 3000 -R /tmp/strc6v/audit /tmp/strc6v/audit/AuditCheck.lean

# 4. Run independent from-scratch brute-force checker for k = 3..6
python3 /tmp/strc6v/verify_hk_independent.py

# 5. Re-run any tamper test (t1..t4, t5, t5b) in /tmp/strc6v/tamper/
BASE_LP=$(cd /workspace/conjectures/formal-conjectures && lake env printenv LEAN_PATH)
for t in t1 t2 t3 t4; do
  /workspace/research/STRC6/run_low.sh 2000 env LEAN_PATH="${BASE_LP}:/tmp/strc6v/tamper/$t" \
    "$LEAN_BIN" -j1 -M 3000 -R "/tmp/strc6v/tamper/$t" "/tmp/strc6v/tamper/$t/HkDisproof.lean"
done
/workspace/research/STRC6/run_low.sh 2000 env LEAN_PATH="${BASE_LP}:/tmp/strc6v/tamper/t5b" \
  "$LEAN_BIN" -j1 -M 3000 -R /tmp/strc6v/tamper/t5b \
  -o /tmp/strc6v/tamper/t5b/HkDisproof.olean /tmp/strc6v/tamper/t5b/HkDisproof.lean
/workspace/research/STRC6/run_low.sh 2500 env LEAN_PATH="${BASE_LP}:/tmp/strc6v/tamper/t5b" \
  "$LEAN_BIN" -j1 -M 3000 -R /tmp/strc6v/tamper/t5b /tmp/strc6v/tamper/t5b/HkBridge.lean
```
