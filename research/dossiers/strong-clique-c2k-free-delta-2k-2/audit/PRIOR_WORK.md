# Prior-Work Check: $C_{2k}$-Free / $C_6$-Free Strong Clique Conjecture (Conj. 7 of `arXiv:1903.06087` / Conj. 5 of `arXiv:2003.10139`)

- **Date:** 2026-11-28 (PST)
- **Author:** Fresh Neon prior-work audit session (`STRC6`)
- **Access & Compute Discipline:** Worked strictly under `/workspace/research/STRC6/`; read-only everywhere else (`L149/`, `S2/`, `G149/`, `LOG.md`, `NEXT/`, `LTS/`, `/workspace/conjectures/formal-conjectures/`). Zero installs, zero registrations/POSTs/logins, read-only GETs and web search only; tiny local scripts (`nice -n 15`, `< 1 s`, `< 50 MB` RAM, zero SAT runs).
- **Epistemic Status:** **Nothing in this document is claimed as a certified result.** The $H_k$ counterexample construction and its brute-force checks are explicitly labeled **unverified candidate** until independently confirmed by a fresh Neon verifier.

---

## Executive Verdict

- **Overall Verdict: `OPEN` (and `NOT MISREAD`).**
  1. **Conjecture 7 of Cames van Batenburg–Kang–Pirot (`arXiv:1903.06087` / *Indag. Math.* 2020), Conjecture 5 of Cho–Choi–Kim–Park (`arXiv:2003.10139` / *JGT* 2021), and Cranston's explicitly ranged restatement in *EJC* Dynamic Survey DS25 (2023, `arXiv:2210.05915v4`, Conjecture `\ref{CvBKP-conj}`, requiring $\Delta \ge \max\{4, 2k-2\}$)** are **literally false** at $\Delta = 2k - 2$ for every integer $k \ge 3$ via the explicit **unverified candidate** family $H_k$ (order $4k-4$, simple, connected, $\Delta = 2k-2$, $C_{\ge 2k}$-free and $P_{2k+2}$-free, $\omega_S(H_k) = 2k^2 - 3k + 2 > 2k^2 - 3k + 1 = (2k-1)(k-1)$). We are **not** misreading the hypotheses: $H_k$ falls squarely inside the explicitly claimed sharpness regime $\Delta \ge 2k - 2$ of all four published/survey/thesis formulations (2018–2023).
  2. **No prior disproof at $\Delta = 2k - 2$ ($k \ge 3$) and no proof of Conjecture 7 / Conjecture 5** were found across all citing papers (2019–2026) in OpenAlex, Semantic Scholar, Crossref, OpenCitations, arXiv, HAL, Google/web search, `lefttosolve.com`, `isitsolved.com`, `erdosproblems.com`, and `erdosproblemaday.com` as of 2026-11-28.
  3. **Exact $C_6$-free strong clique bounds at $\Delta = 4$ (candidate sharp bound $11$) and $\Delta = 5$ (candidate sharp bound $15$, the first case of the repaired conjecture $\Delta \ge 2k-1$) remain `OPEN`.** The best published $C_6$-free bounds are Cho–Choi–Kim–Park (2021) Theorem 1.5 ($\omega_S \le 5\Delta + 25 \Rightarrow 45, 50$) and Remark 1 ($\omega_S \le \lfloor \frac{5(4\Delta+1)}{3} \rfloor \Rightarrow 28, 35$); the best general strong-clique bound is Kumar–Mohar–Pragada (`arXiv:2607.02698`, Jul 2026, $\omega_S \le \lfloor \frac{2607}{1987}\Delta^2 \rfloor \Rightarrow 20, 32$).
- **Recommended Action:** Proceed to [PLAN.md](file:///workspace/research/STRC6/PLAN.md) (Part 2).

---

## 1. Verbatim Conjecture Statements & Exact Hypotheses

All LaTeX sources were downloaded directly via read-only GET from arXiv (`e-print`) and HAL into `/workspace/research/STRC6/sources/`.

### 1.1 Cames van Batenburg, Kang, and Pirot (`arXiv:1903.06087v1`, Mar 14, 2019; *Indagationes Mathematicae* 31(1):64–82, Jan 2020)

- **Source checked:** [strongclique_subm.tex](file:///workspace/research/STRC6/sources/1903.06087/strongclique_subm.tex#L144-L164) (`arXiv:1903.06087v1`, DOI [`10.1016/j.indag.2019.09.003`](https://doi.org/10.1016/j.indag.2019.09.003)) and the post-publication author copy on HAL ([hal-04245515v1](https://hal.science/hal-04245515v1), dated Nov 25, 2021 / deposited Jan 12, 2024; local copy [hal_04245515.pdf](file:///workspace/research/STRC6/sources/hal_04245515.pdf), p. 3). Both have **identical** numbering and wording for Conjecture 7.
- **Numbering verification:** `\newtheorem{theorem}{Theorem}` and `\newtheorem{conjecture}[theorem]{Conjecture}` share a counter (lines 14–18). Preceding items: Conj. 1 (`conj:ErNe`), Conj. 2 (`conj:FGST`), Conj. 3 (`conj:Mah`), Thm. 4 (`thm:Mah`), Thm. 5 (`thm:FSGT`), Thm. 6 (`thm:main,odd`), making `\label{conj:even}` **Conjecture 7**.
- **Verbatim LaTeX (`strongclique_subm.tex`, lines 144–153):**
  ```latex
  We naturally find it interesting to also consider forbidden cycle lengths that are even. 
  In this case, we propose the following behaviour.

  \begin{conjecture}\label{conj:even}
  For a $C_{2k}$-free graph $G$ with $\DeltaG=\Delta$, $\omega_2'(G) \le (2k-1)(\Delta-k+1)$.
  \end{conjecture}

  \noindent
  If true, this is sharp (for $\Delta\ge 2k-2$) by considering some clique on $2k-1$ vertices, to each vertex of which is attached $\Delta-2k+2$ pendant edges. We refer to this construction as a {\em hairy} clique of order $2k-1$.
  ```
- **Exact hypotheses & definitions in `1903.06087`:**
  - **Simple vs. multigraph:** "graph" means finite simple graph throughout (multigraphs are always explicitly named "multigraph", e.g., line 193 "Let $G$ be a graph or multigraph", line 208 "if $G$ is a simple graph", Lemma 13 / `lem:C5` "If $G$ is a $C_5$-free multigraph").
  - **$C_{2k}$-free meaning:** Forbidding $C_{2k}$ as a **subgraph** (not merely induced), confirmed by the proof of Theorem 8(ii) / Claim 16 (`clm:even`, lines 507–513: concatenating a path with $u, v$ yields a $C_{2k}$ subgraph without checking chords).
  - **Parameter $\omega_2'(G)$:** Lines 121–122 & 213: *"a strong clique of $G$ is a set of edges every pair of which are incident or connected by an edge in $G$; the strong clique number $\omega_2'(G)$ of $G$ is the size of a largest such set... Note $\omega_2'(G) = \omega(L(G)^2)$."*
  - **$\Delta$ range:** No lower bound on $\Delta$ is written inside Conjecture 7 itself; the sharpness paragraph immediately states **"(for $\Delta \ge 2k - 2$)"** via the hairy clique of order $2k-1$ (which has $\Delta - 2k + 2 \ge 0$ pendant edges per vertex, giving $\binom{2k-1}{2} + (2k-1)(\Delta - 2k + 2) = (2k-1)(\Delta - k + 1)$ edges).
  - **Supporting theorems in `1903.06087` (Theorem 8, lines 156–163):**
    - (i) $\omega_2'(G) \le 3(\Delta - 1)$ if $G$ is $C_4$-free, provided $\Delta \ge 4$.
    - (ii) $\omega_2'(G) \le 10k^2(\Delta - 1)$ if $G$ is $C_{2k}$-free, $k \ge 3$. *(Note: line 545 actually derives $(5k^2 + 14k)(\Delta - 1) \le 10k^2(\Delta - 1)$ for $k \ge 3$.)*
    - (iii) $\omega_2'(G) \le (2k-1)(\Delta - 1) + 2$ if $G$ is $\{C_{2k}, C_{2k+1}, C_{2k+2}\}$-free, $k \ge 2$.

### 1.2 Cho, Choi, Kim, and Park (`arXiv:2003.10139v1`, Mar 23, 2020; *Journal of Graph Theory* 98(2):326–341, Sep 2021)

- **Source checked:** [Main_2020_3_22.tex](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex#L178-L203) (`arXiv:2003.10139v1`, published under title *"The strong clique index of a graph with forbidden cycles"*, DOI [`10.1002/jgt.22700`](https://doi.org/10.1002/jgt.22700), online Jun 6, 2021). Notably, `2003.10139` already cites the published *Indag. Math.* 2020 version (`\cite{van2020strong}`, [ref.bib](file:///workspace/research/STRC6/sources/2003.10139/ref.bib#L52-L68)).
- **Numbering verification:** `\newtheorem{conjecture}{Conjecture}` uses an independent counter (line 20). Preceding conjectures: Conj. 1 (`conj:ErNe`), Conj. 2 (`conj:bipartite`), Conj. 3 (`conj:c5`), Conj. 4 (`conj:SC`), making `\label{conj:general}` **Conjecture 5**.
- **Verbatim LaTeX (`Main_2020_3_22.tex`, lines 181–188):**
  ```latex
  \begin{conjecture}[\cite{van2020strong}]\label{conj:general}
  For a $C_{2k}$-free graph $G$ with $\Delta(G)\ge 1$, $\SC(G) \leq (2k-1)\Delta(G)-{2k-1\choose 2}$. 
  \end{conjecture}

  If Conjecture~\ref{conj:general} is true, then it is sharp as exhibited by the following graph $H$: attach $\Delta(H)-(2k-2)$ pendent edges to each vertex of a complete graph on $2k-1$ vertices. 
  When $k=2$, however, Conjecture~\ref{conj:general} is false, since a $5$-cycle is $C_4$-free and the entire graph is a strong clique with five edges. 
  For other values of $k$, Conjecture~\ref{conj:general} seems plausible. 
  ```
- **Exact hypotheses & definitions in `2003.10139`:**
  - **Algebraic identity:** $(2k-1)\Delta(G) - \binom{2k-1}{2} = (2k-1)\Delta(G) - (2k-1)(k-1) = (2k-1)(\Delta(G) - k + 1)$, identical to Conjecture 7.
  - **Simple graph & $F$-free meaning:** Line 83 verbatim: *"A graph $G$ is $F$-free for some graph $F$ if $G$ does not contain a subgraph isomorphic to $F$."*
  - **$\Delta$ range & exception noted:** Explicitly stated for **all $\Delta(G) \ge 1$**, noting **only** $k = 2$ ($C_5$ at $\Delta = 2$) as false and explicitly claiming *"For other values of $k$, Conjecture 5 seems plausible."*
  - **Proved results in `2003.10139`:**
    - **Theorem 1.3** (`thm:conj:biparite`, line 218): Resolves Conjecture 9 (`1903.06087`) / Conjecture 6 (`2003.10139`): for $k \ge 2$, any $C_{2k}$-free bipartite graph with $\Delta(G) \ge 1$ satisfies $\omega_S(G) \le k\Delta(G) - (k-1)$.
    - **Theorem 1.4** (`thm:main:coro`, line 226): Strengthens Theorem 1.3 to $\{C_5, C_{2k}\}$-free ($k \ge 4$) and $\{C_3, C_5, C_{2k}\}$-free ($k \in \{2, 3\}$).
    - **Theorem 1.5** (`thm:general`, line 246): For $k \ge 3$, any $C_{2k}$-free graph with $\Delta(G) \ge 1$ satisfies $\omega_S(G) \le (2k-1)\Delta(G) + (2k-1)^2$ (for $k=3$: $5\Delta + 25 \Rightarrow 45$ at $\Delta=4$, $50$ at $\Delta=5$, $55$ at $\Delta=6$).
    - **Remark 1** (line 839): Improves Theorem 1.5 for $\Delta(G) \le 12k - 8$ to $\omega_S(G) \le \frac{(2k-1)(4\Delta(G)+1)}{3}$ (for $k=3$: $\lfloor \frac{5(4\Delta+1)}{3} \rfloor \Rightarrow 28$ at $\Delta=4$, $35$ at $\Delta=5$, $41$ at $\Delta=6$).

### 1.3 Two Additional Authoritative Formulations (2018 PhD Thesis & 2023 Dynamic Survey)

To be completely sure no subsequent erratum or survey narrowed the $\Delta$ hypothesis past $2k-2$, we also inspected:

1. **Wouter Cames van Batenburg's PhD Thesis** (*Cliques, colours and clusters*, Radboud University Nijmegen, 2018; local copy [cvb_thesis.pdf](file:///workspace/research/STRC6/sources/cvb_thesis.pdf), Chapter 4, p. 58, **Conjecture 4.1.8**):
   > **Conjecture 4.1.8.** *Let $k \ge 1$ be an integer. Let $G$ be a graph of maximum degree $\Delta \ge \max(4, k - 1)$. Suppose that either $G$ is $P_{k+3}$-free, or $k + 1$ is even and $G$ is $C_{k+1}$-free. Then $\omega(L(G)^2) \le \omega(L(H_k)^2) = k\bigl(\Delta - \frac{k-1}{2}\bigr)$.*
   - Substituting $k_{\text{thesis}} = 2m - 1$ ($m \ge 3$): **$C_{2m}$-free (or $P_{2m+2}$-free), $\Delta \ge \max(4, 2m - 2) = 2m - 2$, bound $(2m-1)(\Delta - m + 1)$.**
   - **Notation-collision warning:** Cames van Batenburg's thesis uses the symbol $H_k$ to denote the *hairy clique* on $k$ core vertices! Internally in this project we follow `BRIEF_PRIOR.md` / `NEXT_TARGETS.v1.md` and call our counterexample family $H_k$, but any external paper or submission should rename our family (e.g., $X_k$ or $F_k$) to avoid clashing with the thesis notation.
2. **Daniel W. Cranston, Dynamic Survey DS25** (*Coloring, List Coloring, and Painting Squares of Graphs (and Other Related Problems)*, *Electron. J. Combin.* 2023, DOI [`10.37236/10898`](https://doi.org/10.37236/10898), [`arXiv:2210.05915v4`](https://arxiv.org/abs/2210.05915), lines 1843–1846; explicitly acknowledges Wouter Cames van Batenburg on line 3167):
   ```latex
   \begin{conjecture}[\cite{CvBKP}]
   	\label{CvBKP-conj}
   	If $G$ is $C_{2k}$-free with $\Delta\ge \max\{4,2k-2\}$, then $\omega^s(G)\le (2k-1)(\Delta-k+1)$.  
   \end{conjecture}
   ```
   **Crucial observation:** Even Cranston's explicitly guarded 2023 restatement (`\Delta \ge \max\{4, 2k-2\}` — added specifically to avoid the $k=2, \Delta \in \{2, 3\}$ and small-$\Delta$ failures!) **still includes $\Delta = 2k - 2$ for every $k \ge 3$!**

---

## 2. Exhaustive Audit of Citing & Related Literature (2019–2026)

We queried **OpenAlex** (by both DOIs and preprint records: `W2921972394`, `W3012632971`, `W3169953137`, plus `W7167629175` for Kumar–Mohar–Pragada 2026), **Semantic Scholar Graph API** (`DOI:10.1016/j.indag.2019.09.003`, `DOI:10.1002/jgt.22700`, `ARXIV:2003.10139`, `ARXIV:2607.02698`), **Crossref**, **OpenCitations**, **arXiv API & full-text e-print LaTeX inspection**, and **Google / web search** (including `site:arxiv.org`, `site:hal.science`, `site:combinatorics.org`, `site:labri.fr`, `site:ru.nl`, `site:preprints.org`).

### 2.1 Every Paper Citing `arXiv:1903.06087` / *Indag. Math.* 2020 or `arXiv:2003.10139` / *JGT* 2021 (Deduplicated Union)

| # | Year / Date | Authors & Title | Venue / ID | Cites | Inspect Method | Resolves Conj. 7 / 5? | Gives $H_k$ / $\Delta=2k-2$ CE? | Proves $C_6$-free $\Delta=4,5$? |
|---:|---|---|---|---|---|---|---|---|
| 1 | 2020-03 / 2021-09 | **Cho, Choi, Kim, Park**, *The strong clique index of a graph with forbidden cycles* | *JGT* 98(2):326–341 ([`2003.10139`](https://arxiv.org/abs/2003.10139), [`10.1002/jgt.22700`](https://doi.org/10.1002/jgt.22700)) | `1903.06087` | Full LaTeX read | Proves Conj. 9 (bipartite); proves $(2k-1)\Delta + (2k-1)^2$ and $\frac{(2k-1)(4\Delta+1)}{3}$ for $C_{2k}$-free; leaves Conj. 5 open | **No** (notes only $k=2$, $C_5$) | **No** (gives 28 at $\Delta=4$, 35 at $\Delta=5$) |
| 2 | 2021-01 | **Dębski, Śleszyńska-Nowak**, *$t$-Strong Cliques and the Degree-Diameter Problem* | *SIAM J. Discrete Math.* 35(3), [`10.1137/21m1406970`](https://doi.org/10.1137/21m1406970) | `2003.10139` | Abstract + web/citation search | **No** (general $t$-strong cliques $\omega(L(G)^t) \le (2 - c)\Delta^t$, degree-diameter) | **No** | **No** |
| 3 | 2021-03 / 2022 | **Cambie, Cames van Batenburg, de Joannis de Verclos, Kang**, *Maximizing Line Subgraphs of Diameter at Most $t$* | *Trends Math.* 2021 / *SIDMA* 2022 ([`2103.11898`](https://arxiv.org/abs/2103.11898), [`10.1137/21m1437354`](https://doi.org/10.1137/21m1437354)) | `1903.06087` | Full LaTeX grepped | **No** (general $\omega(L(G)^t) \le \frac{3}{2}\Delta^t$, $h_t(\Delta)$) | **No** | **No** |
| 4 | 2022-05 | **Dębski, Śleszyńska-Nowak**, *Strong edge coloring of circle graphs* | *Eur. J. Combin.* 102:103507 ([`10.1016/j.ejc.2022.103507`](https://doi.org/10.1016/j.ejc.2022.103507)) | Both | Abstract + web search + EP#149 note | **No** ($\omega_S \le \frac{5}{4}\Delta^2$ for circle graphs) | **No** | **No** |
| 5 | 2023 (v4) | **Daniel W. Cranston**, *Coloring, List Coloring, and Painting Squares of Graphs (and Other Related Problems)* | *EJC* Dynamic Survey DS25 ([`2210.05915v4`](https://arxiv.org/abs/2210.05915), [`10.37236/10898`](https://doi.org/10.37236/10898)) | Both | Full LaTeX read (L1795–1865, L3088) | **No** — explicitly lists Conjecture `\ref{CvBKP-conj}` with $\Delta \ge \max\{4, 2k-2\}$ as **OPEN** | **No** | **No** |
| 6 | 2026-06 | **Hao, Yang, Yu**, *Strong chromatic index of bipartite graphs* | [`arXiv:2606.23824`](https://arxiv.org/abs/2606.23824) | `1903.06087` + CvB thesis | Full LaTeX grepped | **No** (Brualdi–Quinn Massey strong chromatic index of bipartite graphs) | **No** | **No** |
| 7 | 2026-07-02 | **Kumar, Mohar, Pragada**, *An improved bound for the strong clique index of graphs* | [`arXiv:2607.02698`](https://arxiv.org/abs/2607.02698) | Both (L104) | Full LaTeX read | **No** (proves general $\omega(L(G)^2) \le \frac{2607}{1987}\Delta^2$; disproves $h_3(\Delta)$ conjectures of Cambie et al. 2022; cites `1903.06087` and `2003.10139` only in passing on L104) | **No** | **No** (general bound gives $\le 20$ at $\Delta=4$ and $\le 32$ at $\Delta=5$) |
| 8 | 2026-07-19 | **Davey, Hurley, de Joannis de Verclos, Kang, Volec**, *Strong edge-colouring via local flag algebras* | [`arXiv:2607.17421`](https://arxiv.org/abs/2607.17421) | `1903.06087` (L1560) | Full LaTeX grepped | **No** (proves $\chi'_s \le 1.73\Delta^2$, bipartite $\le 1.6255\Delta^2$, asymmetric bipartite strong clique prop.) | **No** | **No** |
| 9 | 2026-08-04 | **Cames van Batenburg, Korsky**, *Asymptotically attaining the Moore bound* | [`arXiv:2608.03965`](https://arxiv.org/abs/2608.03965) | `1903.06087`, `2607.02698` | Full LaTeX grepped | **No** (asymptotic degree-diameter $n_k(d) = (1+o(1))d^k$ and line-graph diameter $\ell$) | **No** | **No** |
| 10 | 2026-11-07 | **Luo, Yu, Zhou**, *The Brualdi–Quinn conjecture on strong edge-coloring holds fractionally and asymptotically* | [`arXiv:2611.10883`](https://arxiv.org/abs/2611.10883) | `1903.06087` (L101) | Full LaTeX grepped | **No** (fractional and asymptotic Brualdi–Quinn $\chi'_s \le (1+o(1))\Delta_A\Delta_B$ for bipartite graphs) | **No** | **No** |

### 2.2 Additional Related 2019–2026 Papers Checked (Non-Citing or Second-Hop Citations)

- **Cames van Batenburg, de Joannis de Verclos, Kang, Pirot**, *Strong chromatic index and Hadwiger number* ([`arXiv:1905.06031`](https://arxiv.org/abs/1905.06031), *JGT* 2021, [`10.1002/jgt.22788`](https://doi.org/10.1002/jgt.22788)): Full LaTeX grepped. Studies $K_k$-minor-free multigraphs and simple graphs ($\omega_2' \le (k-1)\Delta$ when no $k$ pairwise-distance-2 edges and $\Delta \ge 2k-1$); does not treat $C_{2k}$-free Conjecture 7.
- **Abiad, Coutinho, Kumar, Juliano, Tait**, *Clique and chromatic numbers of graph powers: spectral bounds and anticodes* ([`arXiv:2610.13852`](https://arxiv.org/abs/2610.13852), Oct 9, 2026; cites `2607.02698`): Full LaTeX grepped. Spectral-radius and polynomial bounds for $G^k$ and $L(G)^k$; does not mention $C_{2k}$-free strong clique Conjecture 7 / Conjecture 5.
- **François Pirot**, PhD Thesis *Colouring sparse graphs* (Radboud / Lorraine, 2019, `2019LORR0153`): Web search checked; precedes `2003.10139` and contains the same hairy-clique conjecture as `1903.06087`.
- **Chiarelli–Martínez Barona–Milanič–Monnot–Muršič** (`2006.13822`) & **Hujdurović–Milanič–Ries** (`1609.06961`, `1808.08817`, `1808.09534`): Unrelated terminology ("strong clique" = clique meeting every maximal independent set in CIS/perfect graphs).

---

## 3. Read-Only Status on Problem Trackers (Fresh GETs 2026-11-28 + Local Snapshots)

| Platform / Repo | Local Snapshot Checked | Fresh Read-Only GET (2026-11-28) | Relevant Entries & Exact Status | Impact on Target #1 |
|---|---|---|---|---|
| **`lefttosolve.com`** | [LTS/all.json](file:///workspace/research/LTS/all.json) (59,396 items), [LTS/pages/erdos-149.html](file:///workspace/research/LTS/pages/erdos-149.html) | `GET /api/problems?q=...` for `erdos-149`, `strong clique`, `strong chromatic`, `1903.06087`, `2003.10139`, `C6`, `C_{2k}`; `GET /api/problems/erdos-149` & `arxiv-1905.06031` | **Zero entries** for `1903.06087`, `2003.10139`, Conj. 7, or $C_{2k}$-free strong cliques. Related entries: `arxiv-1905.06031` (*Strong chromatic index and Hadwiger number*, `unformalized`, `liveAgents=0`); `mo-334648` (cubic strong chromatic index, `unformalized`). **Important fresh update on `erdos-149`:** Marked `solved: true` (`polarity: "disproof"`) on **2026-11-28T00:33:43Z** via [`open-math-agents#12588`](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12588) — verified by inspecting the PR diff to be a **pure Lean formalization bug** (`V := Unit`, empty graph `⊥`, `Δ = 0` forcing `k = 0`, where `HasStrongEdgeColoring` demanded a total function `Sym2 Unit → Fin 0`, impossible due to `Sym2.diag ()`). Unrelated to mathematical Erdős #149 or Conj. 7! | **None.** Target #1 is not listed and has zero active agents or claims. |
| **`isitsolved.com`** | [LTS/ISITSOLVED.md](file:///workspace/research/LTS/ISITSOLVED.md), [s_strong_clique_.json](file:///workspace/research/LTS/isitsolved/s_strong_clique_.json), [s_strong_chromatic_index_.json](file:///workspace/research/LTS/isitsolved/s_strong_chromatic_index_.json), [r_strong_edge_.json](file:///workspace/research/LTS/isitsolved/r_strong_edge_.json) | `GET /api/search?q=...` for `strong clique`, `strong chromatic`, `C6-free`, `C_6-free`, `even cycle`, `1903.06087`, `2003.10139`, `erdos 149`, `Batenburg`, `Cho Choi`; `GET /api/open/IIS-O-5183`, `/api/reports?problem=erdos-149`, `/api/reports?problem=IIS-O-5183` | **Zero entries** for `1903.06087`, `2003.10139`, or $C_{2k}$-free strong cliques. Closest entries: `IIS-O-5183` (*Strong edge colouring conjecture*, Open Problem Garden, crawled 2026-11-26, `status: open`, `reports: []`) and `erdos-149` (`reports: []`). Keyword hits for `strong clique` are unrelated (`IIS-O-0075` planted clique, `IIS-O-5202` Reed's conjecture, etc.). | **None.** Zero entries or reports. |
| **`formal-conjectures`** | Local clone `/workspace/conjectures/formal-conjectures/` scanned via regex across all `.lean` files | Checked `lefttosolve` upstream commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` | Only 3 Erdős graph-line files (`ErdosProblems/628.lean`, `810.lean`, `934.lean` — note #934 is $h_t(\Delta)$). **Neither Erdős #149 nor Conjecture 7 / Conjecture 5 is formalized in `formal-conjectures`.** | **None.** |
| **`erdosproblems.com`** | — | `GET https://www.erdosproblems.com/149` & `https://www.erdosproblems.com/forum/thread/149` (page last edited 10 Apr 2026) | Lists Erdős #149 ($\chi'_s \le \frac{5}{4}\Delta^2$) and FGST strong clique relaxation ($\omega(L(G)^2) \le \frac{5}{4}\Delta^2$) as open; 0 proof claims. **Key comment by Wouter Cames van Batenburg (`Wouter CvB`, 28 Oct 2025):** *"For cliques, a similar effect occurs; if you exclude a fixed even cycle from $G$, the best possible upper bound on $\omega(L(G)^2)$ becomes linear in $\Delta$, rather than quadratic, see e.g. Cho, Choi, Kim and Park (2021)."* Confirms the coauthor himself knew of no post-2021 resolution or disproof as of late Oct 2025! | **Supports `OPEN`.** |
| **`erdosproblemaday.com`** | — | `GET https://erdosproblemaday.com/` & `https://erdosproblemaday.com/problem/149` | Lists Erdős #149 as **Open** (database updated 2026-10-26), with 1 literature-derived partial write-up (Aug 11, 2026) noting Kumar–Mohar–Pragada (Jul 2026) gives exact $\max_{\Delta \le 4} \omega(L(G)^2) = 20$ for general graphs. No mention of $C_{2k}$-free or $C_6$-free strong clique bounds. | **None.** |

---

## 4. Candidate $H_k$ Construction: Brute-Force Check & Hypothesis Re-Derivation (**UNVERIFIED CANDIDATE**)

> **Status Label:** Everything in §4 is an **unverified candidate** until independently confirmed by a fresh Neon verifier (and formally verified in Lean 4).

### 4.1 Definition of the Candidate Family $H_k$ ($k \ge 3$)

Following [NEXT_TARGETS.v1.md](file:///workspace/research/NEXT/NEXT_TARGETS.v1.md#L39) (T1) and [NEXT_TARGETS_CRITIQUE.md](file:///workspace/research/NEXT/NEXT_TARGETS_CRITIQUE.md#L97) (§4 T1), for each integer $k \ge 3$, define the finite simple graph $H_k$ on $n = 4k - 4$ vertices partitioned into four sets:
- $U = \{u, v\} = \{0, 1\}$ ($2$ vertices),
- $W = \{w_1, \dots, w_{2k-4}\} = \{2, \dots, 2k-3\}$ ($2k - 4 \ge 2$ vertices),
- $T = \{x, y\} = \{2k-2, 2k-1\}$ ($2$ degree-2 twin vertices),
- $L = \{\ell_1, \dots, \ell_{2k-4}\} = \{2k, \dots, 4k-5\}$ ($2k - 4$ degree-1 pendant leaves),

with edge set $E(H_k) = E_{\text{core}} \sqcup E_{\text{twin}} \sqcup E_{\text{leaf}}$:
1. $E_{\text{core}}$: complete graph on $U \cup W$ minus the single edge $uv$ ($K_{2k-2} - uv$; $\binom{2k-2}{2} - 1 = 2k^2 - 5k + 2$ edges);
2. $E_{\text{twin}} = \{ux, vx, uy, vy\}$ ($4$ edges);
3. $E_{\text{leaf}} = \{w_i \ell_i : 1 \le i \le 2k - 4\}$ ($2k - 4$ edges).

### 4.2 Independent Brute-Force Verification (`k = 3, 4, 5`) — **Unverified Candidate**

We wrote an independent zero-SAT brute-force checker [check_Hk.py](file:///workspace/research/STRC6/check_Hk.py) (run under `nice -n 15`, `< 0.03 s` total, exact canonical DFS for cycle existence and longest cycle/path without relying on `S2/` code):

| $k$ | $|V(H_k)| = 4k-4$ | Simple & Connected | Degree Sequence | $\Delta(H_k) = 2k-2$ | Has $C_6$? | Has $C_{2k}$? | Longest Cycle | Longest Path | All edges clique in $L(H_k)^2$? | $|E(H_k)| = 2k^2-3k+2$ | Conj. 7 / 5 Bound $(2k-1)(\Delta-k+1)$ | Margin |
|---:|---:|:---:|---|---:|:---:|:---:|---:|---:|:---:|---:|---:|---:|
| **3** | 8 | Yes | `[4,4,4,4,2,2,1,1]` | **4** | **False** | **False** ($C_6$) | 5 | 7 ($P_8$-free) | **True** | **11** | 10 | **+1** |
| **4** | 12 | Yes | `[6,6,6,6,6,6,2,2,1,1,1,1]` | **6** | True | **False** ($C_8$) | 7 | 9 ($P_{10}$-free) | **True** | **22** | 21 | **+1** |
| **5** | 16 | Yes | `[8,8,8,8,8,8,8,8,2,2,1,1,1,1,1,1]` | **8** | True | **False** ($C_{10}$) | 9 | *(2k+1=11)* | **True** | **37** | 36 | **+1** |

### 4.3 General Mathematical Re-Derivation ($k \ge 3$) — **Unverified Candidate**

1. **Simple, connected, order, and maximum degree:** By construction $H_k$ is simple, connected, and has $|V(H_k)| = 2 + (2k-4) + 2 + (2k-4) = 4k - 4$. Degrees are $\deg(u) = \deg(v) = (2k-4) + 2 = 2k - 2$, $\deg(w_i) = (2k-3) + 1 = 2k - 2$, $\deg(x) = \deg(y) = 2 \le 2k - 2$ (for $k \ge 3$), and $\deg(\ell_i) = 1 \le 2k - 2$. Hence **$\Delta(H_k) = 2k - 2$**.
2. **$C_{2k}$-free (in fact $C_{\ge 2k}$-free as a subgraph):** Every simple cycle $C$ in $H_k$ avoids all degree-1 leaves $L$, so $V(C) \subseteq U \cup W \cup T$, which has cardinality $(2k - 2) + 2 = 2k$. Thus any cycle of length $\ge 2k$ must have length **exactly** $2k$ and visit every vertex of $U \cup W \cup T$, in particular both $x$ and $y$. Because $N_{H_k}(x) = N_{H_k}(y) = \{u, v\}$, the two cycle edges incident to $x$ must be $ux, xv$ and the two incident to $y$ must be $uy, yv$, forcing the 4-cycle $u - x - v - y - u$ as a proper subcycle of $C$, impossible since $2k \ge 6 > 4$. (Equivalently, indexing $V(C)$ by $\mathbb{Z}/(2k)\mathbb{Z}$, the indices $i_x \neq i_y$ of $x, y$ must satisfy $\{i_x - 1, i_x + 1\} = \{i_u, i_v\} = \{i_y - 1, i_y + 1\} \pmod{2k}$, forcing $2k \mid 4$, contradicting $k \ge 3$.) Hence every simple cycle has length $\le 2k - 1$, so $H_k$ is **$C_{2k}$-free** (and $C_{\ge 2k}$-free).
   - *Bonus:* The same twin argument shows $H_k$ has longest simple path $P_{2k+1}$ (any path visiting both $x, y$ must end at $x$ or $y$, so can contain at most one leaf, giving $\le 1 + (2k-2) + 2 = 2k + 1$ vertices; any path with both ends in $L$ avoids at least one of $x, y$, giving $\le 2 + (2k-2) + 1 = 2k + 1$ vertices). Thus $H_k$ is **also $P_{2k+2}$-free**, refuting *both* clauses of Cames van Batenburg's 2018 PhD thesis Conjecture 4.1.8 at $\Delta = 2k - 2$!
3. **Strong clique of size $2k^2 - 3k + 2$:** $|E(H_k)| = (2k^2 - 5k + 2) + 4 + (2k - 4) = 2k^2 - 3k + 2$. Every pair of distinct edges $e_1, e_2 \in E(H_k)$ is at distance $\le 2$ in $L(H_k)$:
   - *(core, core):* Disjoint $a_1b_1, a_2b_2 \subseteq U \cup W$ have 4 cross-pairs in $U \cup W$; at most one is the missing edge $uv$, leaving $\ge 3$ joining edges.
   - *(core, twin):* Any core edge $ab$ has an endpoint $w \in W$ (since $uv \notin E_{\text{core}}$), and $w$ is adjacent to both $u$ and $v$.
   - *(core, leaf):* Each $w_i \in W$ is adjacent to every other vertex of $U \cup W$, so $w_i\ell_i$ either meets $ab$ or is joined to $ab$ at $w_i$.
   - *(twin, twin):* Disjoint pairs $(ux, vy)$ and $(uy, vx)$ are joined by $uy, vx$ and $ux, vy$, respectively.
   - *(twin, leaf):* Each endpoint $a \in \{u, v\}$ of a twin edge is adjacent to every $w_i \in W$.
   - *(leaf, leaf):* Distinct $w_i\ell_i, w_j\ell_j$ are joined by $w_iw_j \in E_{\text{core}}$.
   Therefore $\omega_S(H_k) = |E(H_k)| = 2k^2 - 3k + 2 > 2k^2 - 3k + 1 = (2k-1)(k-1) = (2k-1)(\Delta - k + 1)$.

### 4.4 The Crucial Question: Is Conjecture 7 Literally False, or Are We Misreading Its Hypotheses?

**Answer: It is literally false — we are NOT misreading its hypotheses.** Let us verify every potential objection carefully and honestly:

1. **Simple graph? Connected? Subgraph $C_{2k}$-free?** Yes on all three: $H_k$ is finite, simple, connected, and contains no $C_{2k}$ subgraph (not even a non-induced one; longest cycle is $2k - 1$).
2. **Wait — what about $\Delta < 2k - 2$?** It is essential to be transparent that $(2k-1)(\Delta - k + 1)$ fails *trivially* for $\Delta < 2k - 2$ (for example, when $k = 3$: $\Delta = 1 \Rightarrow -5$, $\Delta = 2 \Rightarrow 0$, $\Delta = 3 \Rightarrow 5$ while even $K_4$ has $\omega_S = 6$ and $C_6$-free $\Delta = 3$ reaches $8$). Neither `1903.06087` nor `2003.10139` wrote $\Delta \ge 2k - 2$ inside the conjecture display (`2003.10139` wrote $\Delta \ge 1$), so a charitable reader would immediately restrict Conjecture 7 to the regime $\Delta \ge 2k - 2$ where the hairy clique $K_{2k-1}$ is defined — **which is precisely what Cames van Batenburg's thesis (2018, Conjecture 4.1.8) and Cranston's DS25 survey (2023, Conjecture `\ref{CvBKP-conj}`) explicitly did by adding $\Delta \ge \max\{4, 2k - 2\}$!**
3. **Why $H_k$ is genuinely non-trivial (not a small-$\Delta$ technicality):** At **$\Delta = 2k - 2$** ($k \ge 3$), the hairy clique of order $2k - 1$ ALREADY exists with $0$ pendant edges — it is simply $K_{2k-1}$, with $\Delta(K_{2k-1}) = 2k - 2$ and $\omega_S(K_{2k-1}) = \binom{2k-1}{2} = (2k-1)(k-1)$. All four sources (`cvb_thesis` 2018, `1903.06087` / *Indag. Math.* 2020, `2003.10139` / *JGT* 2021, and Cranston DS25 2023) explicitly claim that $K_{2k-1}$ is extremal at $\Delta = 2k - 2$. The candidate family $H_k$ refutes that claim for **every** $k \ge 3$, beating $K_{2k-1}$ by $+1$ edge!
4. **What happens for $\Delta \ge 2k - 1$ (honest boundary of the disproof)?** Extending $H_k$ to $\Delta = 2k - 2 + t$ ($t \ge 0$) by adding $t$ more degree-2 twins to $\{u, v\}$ (or $t$ leaves to each of $u, v$) and $t$ more pendant leaves to each $w_i \in W$ keeps $C_{2k}$-freeness and strong-cliquehood, yielding $2k^2 - 3k + 2 + (2k - 2)t$ edges versus the hairy clique's $(2k - 1)(k - 1 + t) = 2k^2 - 3k + 1 + (2k - 1)t$:
   - At $t = 0$ ($\Delta = 2k - 2$): $H_k$ **strictly beats** the hairy clique by $+1$.
   - At $t = 1$ ($\Delta = 2k - 1$): $H_k^{(1)}$ **ties** the hairy clique at $(2k - 1)k$ (showing extremal non-uniqueness at $\Delta = 2k - 1$!).
   - At $t \ge 2$ ($\Delta \ge 2k$): the hairy clique strictly beats $H_k^{(t)}$ by $t - 1$.
   Thus $H_k$ refutes the published $\Delta \ge 2k - 2$ threshold while leaving the **repaired Conjecture 7 for $\Delta \ge 2k - 1$** plausibly true and wide open — making $C_6$-free $\Delta = 4 \implies \omega_S \le 11$ (sharp via $H_3$) and $\Delta = 5 \implies \omega_S \le 15$ (first sharp confirmation of the repaired conjecture) a clean, tightly linked pair of theorems.

---

## 5. Complete Search Log (Queries, Databases, Dates)

All queries executed read-only on **2026-11-28** (01:29–01:40 PST / 09:29–09:40 UTC); raw outputs archived under `/workspace/research/STRC6/search_results/` and `/workspace/research/STRC6/sources/`.

| # | Database / Endpoint | Exact Query / URL | Date (UTC) | Results & Finding |
|---:|---|---|---|---|
| 1 | arXiv e-print & API | `1903.06087`, `2003.10139`, `2607.02698` | 2026-11-28 | Downloaded full `.tex` sources; extracted verbatim Conj. 7 (`strongclique_subm.tex` L147–152) and Conj. 5 (`Main_2020_3_22.tex` L181–187); confirmed `2607.02698` does not treat $C_{2k}$-free Conj. 7 |
| 2 | HAL Archive | `https://hal.science/hal-04245515/document` | 2026-11-28 | Downloaded 25-page post-publication PDF of *Indag. Math.* 31(1) (2020); confirmed Conj. 7 wording identical to `1903.06087v1` |
| 3 | Author PhD Thesis | `https://woutercvb.github.io/PhDThesisWcamesvanbatenburg.pdf` | 2026-11-28 | Downloaded 137-page thesis (2018); extracted Conj. 4.1.8 (p. 58, explicit $\Delta \ge \max(4, k-1)$, $P_{k+3}$-free or $C_{k+1}$-free); identified $H_k$ notation clash |
| 4 | OpenAlex API | `works/doi:10.1016/j.indag.2019.09.003`, `works/doi:10.1002/jgt.22700`, `filter=cites:W2921972394` (10), `cites:W3012632971` (2), `cites:W3169953137` (2), `cites:W7167629175` (2) | 2026-11-28 | Full citation lists retrieved; 0 disproofs of Conj. 7/5, 0 exact $C_6$-free $\Delta=4,5$ bounds |
| 5 | OpenAlex API (broad) | `search="strong clique number"`, `"strong clique index"`, `"strong clique" "forbidden"`, `"strong clique" "C6-free"`, `"strong clique" "even cycle"`, `"omega(L(G)^2)"`, `"strong clique C_4-free OR C_6-free OR bipartite OR even cycle"` (`publication_year:>2018`) | 2026-11-28 | Checked all relevant graph-theory hits (including `2610.13852`, `2607.17421`, `2611.10883`, `2608.03965`); none resolve Conj. 7/5 |
| 6 | Semantic Scholar API | `paper/DOI:10.1016/j.indag.2019.09.003/citations` (9), `DOI:10.1002/jgt.22700/citations` (2), `ARXIV:2003.10139/citations` (0), `ARXIV:2607.02698/citations` (2) *(note: `ARXIV:1903.06087` returned HTTP 429; DOI record returned all 9 citations including `2606.23824`)* | 2026-11-28 | Surfaced `arXiv:2606.23824` (Hao–Yang–Yu, Jun 2026); full LaTeX grepped, unrelated to Conj. 7 |
| 7 | Crossref & OpenCitations API | `10.1016/j.indag.2019.09.003` (3), `10.1002/jgt.22700` (1) | 2026-11-28 | All citing DOIs (`10.1002/jgt.22700`, `10.1007/978-3-030-83823-2_52`, `10.1016/j.ejc.2022.103507`, `10.1137/21m1406970`) already covered in Table 2.1 |
| 8 | arXiv API + e-print grep | `all:"strong clique"`, `all:"strong clique index"`, `all:"strong clique number"`, `all:"1903.06087" OR all:"2003.10139"`, `all:"Cames van Batenburg" AND all:"strong"`, `all:"strong chromatic index" AND (C_6-free / even cycle)`, `au:Cranston AND ti:"Squares of Graphs"`, `au:Debski AND ti:"Strong"` + full e-print grep of `2606.23824`, `2607.17421`, `2611.10883`, `2610.13852`, `2608.03965`, `2103.11898`, `1905.06031`, `2210.05915v4`, `2305.11763v2` | 2026-11-28 | Confirmed Cranston DS25 (`2210.05915v4`, L1845) explicitly states Conj. 7 with $\Delta \ge \max\{4, 2k-2\}$ as open; no citing arXiv paper disproves Conj. 7 or proves $C_6$-free $\Delta=4,5$ |
| 9 | Web / Google Search (14 queries) | Queries covering *Indag. Math.* 2020, *JGT* 2021, `"C_6-free" / "C_{2k}-free" "strong clique"`, `"(2k-1)(Delta-k+1)"`, `"hairy clique"`, `site:combinatorics.org`, `site:erdosproblemaday.com`, `site:arxiv.org`, `site:labri.fr`, `site:preprints.org`, `site:ru.nl`, Dębski–Śleszyńska-Nowak (2021, 2022), Pirot thesis | 2026-11-28 | Zero disproofs or exact $C_6$-free $\Delta=4,5$ bounds found |
| 10 | `isitsolved.com` (fresh GETs + `LTS/isitsolved/`) | `/api/search?q=` for 10 queries (`strong clique`, `strong chromatic`, `C6-free`, `C_6-free`, `even cycle`, `1903.06087`, `2003.10139`, `erdos 149`, `Batenburg`, `Cho Choi`); `/api/open/IIS-O-5183`; `/api/reports?problem=erdos-149`, `IIS-O-5183` | 2026-11-28 | Zero entries/reports for Conj. 7/5 or $C_6$-free strong cliques; `IIS-O-5183` & `erdos-149` open with 0 reports |
| 11 | `lefttosolve.com` (fresh GETs + `LTS/all.json`) | `/api/problems?q=` for 7 queries; `/api/problems/erdos-149`, `/api/problems/arxiv-1905.06031`; GitHub PR `open-math-agents#12588` | 2026-11-28 | Zero entries for `1903.06087` / `2003.10139`; `erdos-149` disproof PR #12588 verified as trivial `Unit` / `Δ = 0` Lean statement bug |
| 12 | `erdosproblems.com`, `erdosproblemaday.com`, `formal-conjectures` | `GET /149`, `/forum/thread/149`, `erdosproblemaday.com/problem/149`, local `.lean` regex scan | 2026-11-28 | Confirmed open; Wouter Cames van Batenburg's Oct 28, 2025 forum comment cites Cho–Choi–Kim–Park (2021) as latest on $C_{2k}$-free strong cliques |
