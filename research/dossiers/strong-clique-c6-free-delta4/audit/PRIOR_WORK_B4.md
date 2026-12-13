# Targeted Prior-Work Check: Exact Strong Clique Number $\max \omega'_2(G) = 11$ for $C_6$-Free Graphs with $\Delta \le 4$ (and $\Delta = 5$ Bound $15$)

- **Date:** 2026-11-28 (PST / UTC)
- **Scope:** Fresh independent prior-work audit per [BRIEF_PRIOR_B4.md](file:///workspace/research/STRC6/BRIEF_PRIOR_B4.md).
- **Target questions:**
  1. Is the exact value $\max\{\omega'_2(G) : G \text{ simple, } C_6\text{-free, } \Delta(G) \le 4\} = 11$ (or any upper bound $\le 11$ for $C_6$-free graphs with $\Delta \le 4$, or any small-$\Delta$ exact value for general $C_6$-free / $C_{2k}$-free graphs with $k \ge 3$) already known, implied, or stated anywhere in the literature, surveys, theses, or online databases?
  2. Is the corresponding $C_6$-free bound $\omega'_2(G) \le 15$ at $\Delta = 5$ (sharp via hairy $K_5$ and $G_3^{(1)}$) already known, implied, or stated anywhere?
- **Access & Compute Discipline:** Wrote only [PRIOR_WORK_B4.md](file:///workspace/research/STRC6/PRIOR_WORK_B4.md) and temporary scratch files under `/tmp/strc6pw2/`. Zero installs, zero registrations/POSTs/logins, read-only GETs and web searches only; tiny local inspection scripts under `nice -n 15`.
- **Epistemic Boundary:** This document evaluates **prior-work novelty only**. Formal verification of the $\Delta \le 4$ bound $\omega'_2(G) \le 11$ (conditional on external `cake_lpr` UNSAT certificates) is audited separately in [VERIFY_B4.md](file:///workspace/research/STRC6/VERIFY_B4.md); $\Delta = 5 \implies \omega'_2(G) \le 15$ is treated strictly as an open candidate.

---

## Executive Verdict

- **Primary Verdict ($\boldsymbol{C_6}$-free, $\boldsymbol{\Delta \le 4}$: $\boldsymbol{\max \omega'_2(G) = 11}$): `NEW`** (**High confidence** — neither `KNOWN` nor `IMPLIED`).
  - **No published theorem, lemma, remark, thesis, survey, or database implies $\omega'_2(G) \le 11$ for general $C_6$-free graphs with $\Delta \le 4$.**
  - In fact, the **best prior proved upper bound** applicable to all $C_6$-free graphs with $\Delta \le 4$ is not even a $C_6$-free theorem: it is the **general** strong-clique bound of **Kumar–Mohar–Pragada** (`arXiv:2607.02698`, Jul 2026), $\omega'_2(G) \le \lfloor \frac{2607}{1987}\cdot 4^2 \rfloor = \mathbf{20}$ (previously Faron–Postle 2019 gave $\lfloor \frac{4}{3}\cdot 4^2 \rfloor = \mathbf{21}$). The best **$C_6$-free-specific** proved bound is Cho–Choi–Kim–Park (2021) Remark 1, $\lfloor \frac{5(4\cdot 4 + 1)}{3} \rfloor = \mathbf{28}$ (worse than the trivial greedy bound $2\Delta^2 - 2\Delta + 1 = 25$).
  - Every published bound yielding $\le 11$ at $\Delta = 4$ imposes **strictly stronger forbidden-subgraph hypotheses** that exclude the extremal witness $H_3$ (also denoted $G_3$):
    - $C_4$-free ($\Delta \ge 4$): $\le 3(\Delta - 1) = \mathbf{9}$ (Cames van Batenburg–Kang–Pirot 2020, Thm. 8(i));
    - Bipartite $C_6$-free or $\{C_3, C_5, C_6\}$-free: $\le 3\Delta - 2 = \mathbf{10}$ (Cho–Choi–Kim–Park 2021, Thms. 1.3 & 1.4(ii));
    - Girth $\ge 6$ (hence girth $\ge 7$, i.e. $\{C_3, C_4, C_5\}$-free): $\le 2\Delta - 1 = \mathbf{7}$ (Cames van Batenburg 2018 thesis Lem. 4.1.12 + Lem. 4.1.14; CCKP 2021 Thm. 1.4(ii) at $k=2$);
    - $P_6$-free: $\le 3(\Delta - 1) + 2 = \mathbf{11}$ (CvBKP 2020 Thm. 20(i) at $\kappa = 5$; $H_3$ contains $P_7$).
  - Conversely, all four authoritative statements of the $C_{2k}$-free strong-clique conjecture — Cames van Batenburg's 2018 thesis (Conj. 4.1.8, $\Delta \ge \max(4, k-1)$), Cames van Batenburg–Kang–Pirot (`1903.06087` / *Indag. Math.* 2020, Conj. 7), Cho–Choi–Kim–Park (`2003.10139` / *JGT* 2021, Conj. 5), and **Cranston's May 29, 2026 revision of Dynamic Survey DS25** (`2210.05915`, Conj. `\ref{CvBKP-conj}`, $\Delta \ge \max\{4, 2k-2\}$) — **conjecture** the bound $(2k-1)(\Delta - k + 1) = \mathbf{10}$ at $(k=3, \Delta=4)$, which is **contradicted** by $\omega'_2(H_3) = 11$.
- **Secondary Verdict ($\boldsymbol{C_6}$-free, $\boldsymbol{\Delta \le 5}$: $\boldsymbol{\max \omega'_2(G) = 15}$): `NEW` (OPEN)** (**High confidence** — neither `KNOWN` nor `IMPLIED`).
  - Matches the unproved conjectured value $(2k-1)(\Delta - k + 1) = 5(5-3+1) = \mathbf{15}$ (first case of the repaired threshold $\Delta \ge 2k - 1$).
  - The best prior proved upper bound applicable to all $C_6$-free graphs with $\Delta \le 5$ is again Kumar–Mohar–Pragada (Jul 2026), $\lfloor \frac{2607}{1987}\cdot 5^2 \rfloor = \mathbf{32}$ (previously Faron–Postle gave $\mathbf{33}$; Cho–Choi–Kim–Park Remark 1 gives $\mathbf{35}$).
- **Caveats:** See §7 (paywalled full-text verification boundary for six secondary journal papers whose abstracts/DS25 summaries were verified; authenticated House of Graphs search endpoints; unindexed private manuscripts).

---

## Master Comparison Table (Evaluated at $k = 3$, $\Delta = 4$ and $\Delta = 5$)

All evaluations below were independently verified by exact arithmetic. Notation: $\omega'_2(G) = \omega_S(G) = \omega^s(G) = \omega(L(G)^2)$; $\chi'_s(G) = \chi'_2(G) = \chi^s(G) = \chi(L(G)^2)$; $H$-free means no **subgraph** isomorphic to $H$ unless explicitly marked *induced*.

| Source | Exact Statement (Class & Parameter) | Value at $k=3, \Delta=4$ | Value at $k=3, \Delta=5$ | Applies to all $C_6$-free? | Relation to $\le 11$ ($\Delta=4$) & $\le 15$ ($\Delta=5$) |
|---|---|---:|---:|:---:|---|
| Trivial greedy bound | All $G$: $\omega'_2 \le \chi'_s \le 2\Delta^2 - 2\Delta + 1$ | 25 | 41 | Yes | Does not imply ($25 > 11$, $41 > 15$) |
| **Śleszyńska-Nowak (2016)** [`1504.06585`](https://arxiv.org/abs/1504.06585) | All $G$: $\omega'_2 \le \frac{3}{2}\Delta^2$ | 24 | 37 | Yes | Does not imply |
| **Faron–Postle (2019)** [`1708.02264`](https://arxiv.org/abs/1708.02264) | All $G$: $\omega'_2 \le \frac{1}{3}\sigma^2 \le \frac{4}{3}\Delta^2$ | 21 ($\frac{64}{3}$) | 33 ($\frac{100}{3}$) | Yes | Does not imply |
| **Kumar–Mohar–Pragada (2026)** [`2607.02698`](https://arxiv.org/abs/2607.02698) | All $G$: $\omega'_2 \le \frac{2607}{1987}\Delta^2$ (exact $\max_{\Delta\le 4}\omega'_2 = 20$) | **20** ($\frac{41712}{1987}$) | **32** ($\frac{65175}{1987}$) | **Yes** *(best proved general bound)* | Does not imply ($20 > 11$, $32 > 15$) |
| **Chung–Gyárfás–Tuza–Trotter (1990)** | $2K_2$-free $G$ ($L(G)^2$ complete): $|E(G)| \le \frac{5}{4}\Delta^2$ (even), $\frac{5\Delta^2-2\Delta+1}{4}$ (odd) | 20 | 29 | No ($2K_2$-free only) | Does not imply ($20 > 11$, $29 > 15$) |
| **Horák (1990) / Cranston (2006) / HSY (2018)** | All $\Delta \le 4$: $\chi'_s \le 23 / 22 / 21$ | 23 / 22 / 21 | — | Yes ($\Delta \le 4$) | Does not imply |
| **CvBKP (2020)** [`1903.06087`](https://arxiv.org/abs/1903.06087) **Thm. 6(i)** | $C_3$-free: $\omega'_2 \le \frac{5}{4}\Delta^2$ | 20 | 31 | No ($C_3$-free) | Does not imply |
| **FGST (1990) / CvBKP (2020) Thm. 6(ii)** | Bipartite / $C_5$-free: $\omega'_2 \le \Delta^2$ | 16 | 25 | No ($C_5$-free) | Does not imply |
| **CvBKP (2020) Conj. 7 / CCKP (2021) Conj. 5 / CvB Thesis Conj. 4.1.8 / DS25 Conj. `\ref{CvBKP-conj}`** | *Conjectured* ($C_{2k}$-free, $\Delta \ge \max\{4, 2k-2\}$): $\omega'_2 \le (2k-1)(\Delta - k + 1)$ | **10** *(conj.)* | **15** *(conj.)* | Conjecture only | **Contradicts** $=11$ at $\Delta=4$ (disproved by $H_3$); **matches** $15$ at $\Delta=5$ (unproved) |
| **CvBKP (2020) Thm. 8(i)** | $C_4$-free, $\Delta \ge 4$: $\omega'_2 \le 3(\Delta - 1)$ (exact) | 9 | 12 | **No** (forbids $C_4$) | Does not apply ($H_3$ has $C_4$'s) |
| **CvBKP (2020) Thm. 8(ii)** | $C_{2k}$-free, $k \ge 3$: $\omega'_2 \le 10k^2(\Delta-1)$ *(proof L545: $(4k^2+10k-10)\Delta+1-2k-2k^2$)* | 270 *(201)* | 360 *(257)* | Yes | Does not imply |
| **CvBKP (2020) Thm. 8(iii)** | $\{C_{2k}, C_{2k+1}, C_{2k+2}\}$-free, $k \ge 2$: $\omega'_2 \le (2k-1)(\Delta - 1) + 2$ | **17** | **22** | **No** (forbids $C_7, C_8$) | Does not imply ($17 > 11$, $22 > 15$) |
| **CvBKP (2020) Thm. 20(i) / Thesis Thm. 4.1.9** | $P_{\kappa+1}$-free ($\kappa \ge 3$): $\omega'_2 \le (\kappa-2)(\Delta-1)+2$ | 17 ($\kappa=7$); 11 ($\kappa=5$) | 22 ($\kappa=7$); 14 ($\kappa=5$) | **No** ($P_{\kappa+1}$-free) | $\kappa=7$ ($P_8$-free) gives $17, 22$; $\kappa=5$ ($P_6$-free) excludes $H_3$ |
| **CvBKP (2020) Thm. 10** | $\{C_3, C_5, C_{2k}, C_{2k+2}\}$-free: $\omega'_2 \le \max\{k\Delta, 2k(k-1)\}$ | 12 | 15 | **No** (forbids $C_3, C_5, C_8$) | Does not apply; even gives $12 > 11$ at $\Delta=4$ |
| **CCKP (2021)** [`2003.10139`](https://arxiv.org/abs/2003.10139) **Thm. 1.5** | $C_{2k}$-free, $k \ge 3$: $\omega_S \le (2k-1)\Delta + (2k-1)^2$ | **45** | **50** | Yes | Does not imply |
| **CCKP (2021) Remark 1** | $C_{2k}$-free, $\Delta \le 12k-8$: $\omega_S \le \frac{(2k-1)(4\Delta+1)}{3}$ | **28** ($\frac{85}{3}$) | **35** ($\frac{105}{3}$) | **Yes** *(best proved $C_6$-free-specific bound)* | Does not imply ($28 > 11$, $35 > 15$) |
| **CCKP (2021) Thm. 1.3 & Thm. 1.4(ii)** | Bipartite $C_{2k}$-free / $\{C_3, C_5, C_{2k}\}$-free ($k\in\{2,3\}$): $\omega_S \le k\Delta - (k-1)$ (exact) | 10 | 13 | **No** (forbids $C_3, C_5$) | Does not apply ($H_3$ has $C_3, C_5$) |
| **CCKP (2021) Lem. 3.2 + Thm. 1.3** | $\{C_5, C_6\}$-free: $\omega_S \le 4\Delta - 3$ | 13 | 17 | **No** (forbids $C_5$) | Does not imply AND forbids $C_5$ |
| **CvB Thesis Lem. 4.1.12 + 4.1.14 / CCKP Thm. 1.4(ii) ($k=2$)** | Girth $\ge 6$ (hence girth $\ge 7$, $\{C_3,C_4,C_5\}$-free): $\omega'_2 \le 2\Delta - 1$ (exact) | 7 | 9 | **No** (girth $\ge 6$) | Does not apply |
| **Dębski–Śleszyńska-Nowak (2021)** *Graphs Combin.* | Claw-free: $\omega'_2 \le \Delta^2 + \frac{1}{2}\Delta$ | 18 | 27 | **No** (claw-free) | Does not imply |
| **Dębski–Śleszyńska-Nowak (2019/2021)** *AMUC* / *SIDMA* | Girth $\ge 2t + 2x + 1$ ($t=2, x=0 \Rightarrow g \ge 5$): $\omega'_2 \le 2^{t+2}\Delta^{t-x-1} = 16\Delta$ | 64 | 80 | **No** (girth $\ge 5$) | Does not imply |
| **Dębski–Śleszyńska-Nowak (2022)** *EJC* | Circle graphs: $\omega'_2 \le \frac{5}{4}\Delta^2$ | 20 | 31 | **No** (circle graphs) | Does not imply |
| **Lv–Li–Yu (2018)** *DAM* | $\Delta = 4$, $\mathrm{mad}(G) < \frac{61}{18}$ (tightest): $\chi'_s \le 16$ | 16 | — | **No** ($\mathrm{mad}$ bound) | Does not imply ($16 > 11$) |

---

## Detailed Source-by-Source Audit

### 1. Faron & Postle (2019) and Every Related Postle / Faron Paper

- **Exact Bibliographic Correction:** `arXiv:1708.07535` (queried with `?` in the brief) is an unrelated astrophysics manuscript (`odowd+17_1422_arxiv.tex`). The actual Faron–Postle preprint is **[`arXiv:1708.02264`](https://arxiv.org/abs/1708.02264)** (*"On the clique number of the square of a line graph and its relation to Ore-degree"*, submitted Aug 7, 2017; full 663-line `.tex` inspected in `/tmp/strc6pw2/arxiv/1708.02264/main.tex`), published as:
  > M. Faron and L. Postle, *"On the clique number of the square of a line graph and its relation to maximum degree of the line graph"*, *Journal of Graph Theory* 92(3):261–274 (Nov 2019), DOI [`10.1002/jgt.22452`](https://doi.org/10.1002/jgt.22452).
  The title change reflects the identity $\sigma(G) := \max_{uv \in E(G)}(d(u) + d(v)) = \Delta(L(G)) + 2$ for simple graphs; the Crossref/Semantic Scholar abstract of the *JGT* 2019 publication matches `1708.02264` word-for-word except for adding $= \Delta(L(G)) + 2$.
- **Complete Inventory of Results in Faron–Postle (`1708.02264`):**
  1. **Theorem 1.5 (`bip_sigma_G`):** For any bipartite multigraph $G$, $\omega(L(G)^2) \le \frac{1}{4}\sigma(G)^2 \le \Delta(G)^2$. (*Values:* $\le 16$ at $\Delta=4$, $\le 25$ at $\Delta=5$; bipartite only.)
  2. **Theorem 1.6 (`bip_G_sigma_H`):** For any bipartite multigraph $G$ and $H \subseteq G$ with $E(H)$ a clique in $L(G)^2$, $|E(H)| \le \Delta(H)(\sigma_G(H) - \Delta(H)) \le \frac{1}{4}\sigma_G(H)^2$. (*Bipartite only.*)
  3. **Conjecture 1.7 (`bip_H_sigma_H_conj`) & Theorem 1.8 (`reduction`):** Conditional reduction: if every proper bipartite subgraph $H' \subset H$ satisfies $|E(H')| \le a\,\sigma_{G[V(H')]}(H')^2$ ($a \in [1/4, 1/3]$), then $|E(H)| \le \frac{1+a}{4}\sigma_G(H)^2$.
  4. **Corollary 1.9 (`bip_H_sigma_H_2`) & Corollary 1.10 (`gen_4_3_delta`):** Unconditional general bounds $|E(H)| \le \frac{1}{3}\sigma_G(H)^2 \le \frac{1}{3}\sigma(G)^2$ and $\omega(L(G)^2) \le \frac{4}{3}\Delta(G)^2$.
     - *Evaluation at $\Delta = 4$:* $\lfloor \frac{4}{3}\cdot 16 \rfloor = \lfloor 21.333\ldots \rfloor = \mathbf{21}$ (does not imply $\le 11$).
     - *Evaluation at $\Delta = 5$:* $\lfloor \frac{4}{3}\cdot 25 \rfloor = \lfloor 33.333\ldots \rfloor = \mathbf{33}$ (does not imply $\le 15$).
  5. **Fractional strong chromatic index (p. 3 / L218):** $\chi_f(L(G)^2) \le \frac{5}{3}\Delta(G)^2$ ($\le 26.67$ at $\Delta=4$, $\le 41.67$ at $\Delta=5$).
  6. **Theorem 1.11 (`stability`, + Lemmas 4.1–4.2):** For any $\varepsilon \in [0, 1]$ and any **bipartite** graph $G$ with $\omega(L(G)^2) \ge (1 - \varepsilon)\Delta(G)^2$, $G$ contains $K_{r,r}$ with $r = (1 - \sqrt{8}\varepsilon^{1/4})\Delta(G)$.
     - *Check of indirect $C_6$-free consequence:* Since $K_{3,3}$ contains $C_6$, a **bipartite** $C_6$-free graph cannot have $r > 2$ (equivalently $\lceil r \rceil \ge 3$). At $\Delta = 4$, $(1 - \sqrt{8}\varepsilon^{1/4})\cdot 4 > 2 \iff \varepsilon < 2^{-10} = \frac{1}{1024}$, yielding only $\omega(L(G)^2) \le 15$; at $\Delta = 5$, $\varepsilon < (3/(5\sqrt{8}))^4 \approx 0.002025$, yielding only $\omega(L(G)^2) \le 24$. Neither applies to non-bipartite $C_6$-free graphs, and both are far weaker than $11$ and $15$.
  - **Small-$\Delta$ or forbidden-cycle theorems in Faron–Postle:** **None.**
- **All Other Faron / Postle Papers Checked (OpenAlex author IDs `A5012423634`, `A5073051457`, HAL, arXiv):**
  - **Maxime Faron:** `10.1002/jgt.22452` (`1708.02264`) is his sole indexed graph-theory publication (zero HAL records, zero other arXiv/OpenAlex works).
  - **Luke Postle:** Screened all 50 related OpenAlex works. The only other paper on strong edge coloring / $L(G)^2$ is **Bonamy–Perrett–Postle** (`arXiv:1810.06704`, *JCTB* 155:278–317, 2022; full `.tex` inspected), Theorem 1.4: $\chi'_s(G) \le 1.835\Delta^2$ for sufficiently large $\Delta$ (asymptotic coloring bound, not valid for $\Delta \in \{4, 5\}$ and formally $29.36$ / $45.875$). Postle's remaining graph-square papers (e.g., Bonamy–Cranston–Postle, *JCTB* 2018, planar graphs of girth $\ge 5$ are square $(\Delta+2)$-choosable) concern vertex squares $G^2$, not $L(G)^2$.
  - **Citing papers of Faron–Postle (all 15 OpenAlex citing records checked):** Every citing work — including CvBKP (2020), CCKP (2021), Dębski–Śleszyńska-Nowak (2021a, 2021b, 2022), Cambie et al. (2022), Xu–Zhang (2022, $P_5$-free edge 2-neighborhood $\le \frac{5}{4}\Delta^2$), Cranston DS25 (2023/2026), Cranston–Yu (2024, vertex squares $G^2$ for $\mathrm{mad} < 4$), Davey et al. (`2607.17421`), and Kumar–Mohar–Pragada (`2607.02698`) — was inspected. **None** derives $\omega'_2 \le 11$ ($\Delta = 4$) or $\le 15$ ($\Delta = 5$) for $C_6$-free graphs.

---

### 2. Cames van Batenburg–Kang–Pirot (`1903.06087` / *Indag. Math.* 2020) & 2018 PhD Thesis (Ch. 4)

All 1,002 lines of [strongclique_subm.tex](file:///workspace/research/STRC6/sources/1903.06087/strongclique_subm.tex), the post-publication HAL author PDF [hal_04245515.pdf](file:///workspace/research/STRC6/sources/hal_04245515.pdf) (verified identical in theorem numbering and wording), and the complete Chapter 4 (pp. 55–82) of Wouter Cames van Batenburg's 2018 PhD thesis [cvb_thesis.pdf](file:///workspace/research/STRC6/sources/cvb_thesis.pdf) were read directly.

#### 2.1 Theorem 8 Parts (i)–(iii) and All Other Results in `1903.06087` / *Indag. Math.* 31(1):64–82 (2020)

- **Conjecture 7 (`conj:even`, L147–152):** For a $C_{2k}$-free graph $G$ with $\Delta(G) = \Delta$, $\omega'_2(G) \le (2k-1)(\Delta - k + 1)$, explicitly claimed sharp for $\Delta \ge 2k - 2$ via the hairy clique of order $2k - 1$.
  - *At $k = 3, \Delta = 4$:* predicts $\le 5(4 - 3 + 1) = \mathbf{10}$ — **contradicted** by $H_3$ ($\omega'_2(H_3) = 11$).
  - *At $k = 3, \Delta = 5$:* predicts $\le 5(5 - 3 + 1) = \mathbf{15}$ — **matches** candidate bound $15$ (conjectural only).
- **Theorem 8 (`thm:main,even`, L156–163):**
  - **(i) $C_4$-free, $\Delta \ge 4$:** $\omega'_2(G) \le 3(\Delta - 1)$ (exact, sharp via hairy $K_3$).
    - *Evaluated:* **$9$** at $\Delta = 4$, **$12$** at $\Delta = 5$. **Does not apply** to general $C_6$-free graphs because $C_4$ is allowed ($H_3$ contains multiple $4$-cycles, e.g., $u - x - v - y - u$).
  - **(ii) $C_{2k}$-free, $k \ge 3$:** $\omega'_2(G) \le 10k^2(\Delta - 1)$.
    - *Evaluated at $k = 3$:* $90(\Delta - 1) = \mathbf{270}$ at $\Delta = 4$ and $\mathbf{360}$ at $\Delta = 5$. Even using the sharper unrounded proof line L545, $(4k^2 + 10k - 10)\Delta + 1 - 2k - 2k^2 \le (5k^2 + 14k)(\Delta - 1)$, gives $56\Delta - 23 = \mathbf{201}$ at $\Delta = 4$ and $\mathbf{257}$ at $\Delta = 5$ (and $87(\Delta - 1) = 261, 348$). **Does not imply $\le 11$ or $\le 15$.**
  - **(iii) $\{C_{2k}, C_{2k+1}, C_{2k+2}\}$-free, $k \ge 2$:** $\omega'_2(G) \le (2k-1)(\Delta - 1) + 2$.
    - *Evaluated at $k = 3$ ($\{C_6, C_7, C_8\}$-free):* $5(\Delta - 1) + 2 = \mathbf{17}$ at $\Delta = 4$ and $\mathbf{22}$ at $\Delta = 5$. **Both requires forbidding $C_7, C_8$ and exceeds $11$ and $15$.**
- **Theorem 20 (`thm:3cycles`, L565–575, strengthening Thm. 8(iii)):**
  - **(i) $P_{\kappa+1}$-free ($\kappa \ge 3$):** $\omega(L(G)^2) \le (\kappa - 2)(\Delta - 1) + 2$. At $\kappa = 7$ ($P_8$-free, satisfied by $H_3$): $\mathbf{17}$ at $\Delta = 4$, $\mathbf{22}$ at $\Delta = 5$. (Note $\kappa = 5$, i.e. $P_6$-free, gives $3(\Delta-1)+2 = 11$ at $\Delta = 4$ and $14$ at $\Delta = 5$, but $C_6$-free does not imply $P_6$-free — $H_3$ contains $P_7$.)
  - **(ii) $\{C_{\ell-1}, C_\ell, C_{\ell+1}\}$-free ($\ell \ge 5$):** $\omega(L(G)^2) \le (\ell - 2)(\Delta - 1) + 2$. At $\ell = 7$ ($\{C_6, C_7, C_8\}$-free): $\mathbf{17}$ ($\Delta = 4$), $\mathbf{22}$ ($\Delta = 5$). At $\ell = 5$ ($\{C_4, C_5, C_6\}$-free): $11$ ($\Delta = 4$), $14$ ($\Delta = 5$), but this already forbids $C_4$ and $C_5$ (where Thm. 8(i) gives $9, 12$).
- **Theorem 6 (odd cycles, L130–137):** $C_3$-free $\le \frac{5}{4}\Delta^2$ ($20, 31$); $C_5$-free $\le \Delta^2$ ($16, 25$, strengthened via Theorem 11 / Lemma 12 to $\frac{1}{4}\sigma_G^2$); $C_{2k+1}$-free ($k \ge 3$, $\Delta \ge 3k^2+10k \ge 57$) $\le \Delta^2$ (inapplicable at $\Delta \in \{4, 5\}$).
- **Conjecture 9, Theorem 10, Lemma 22, Theorem 23 (bipartite / $\{C_3, C_5\}$-free, L170–180, L797–811):**
  - Theorem 10 / 23: $\{C_3, C_5, C_{2k}, C_{2k+2}\}$-free $\implies \omega'_2 \le \max\{k\Delta, 2k(k-1)\}$. At $k = 3$: $\max\{3\Delta, 12\} = \mathbf{12}$ at $\Delta = 4$, $\mathbf{15}$ at $\Delta = 5$ — **does not apply** to general $C_6$-free graphs (forbids $C_3, C_5, C_8$) and still exceeds $11$ at $\Delta = 4$.
  - Lemma 22 (`lem:reduction`): For any vertex-deletion-closed $\{C_3, C_5\}$-free class $\mathcal{G}$, $\max_{G \in \mathcal{G}} \omega'_2(G) = \max_{G \in \mathcal{G}_{\mathrm{bip}}} \omega'_2(G)$.

#### 2.2 Wouter Cames van Batenburg, PhD Thesis (*Cliques, colours and clusters*, Radboud Univ. Nijmegen, 2018), Chapter 4 (pp. 55–82)

- **Conjecture 4.1.8 (p. 58):** For $k_{\text{th}} \ge 1$ and $\Delta \ge \max(4, k_{\text{th}} - 1)$, if $G$ is $P_{k_{\text{th}}+3}$-free OR ($k_{\text{th}}+1$ even and $C_{k_{\text{th}}+1}$-free), then $\omega(L(G)^2) \le k_{\text{th}}(\Delta - \frac{k_{\text{th}}-1}{2})$ (attained by the hairy clique, denoted $H_{k_{\text{th}}}$ in the thesis). At $k_{\text{th}} = 5$ ($P_8$-free or $C_6$-free, $\Delta \ge 4$): predicts $\le 5(\Delta - 2) = \mathbf{10}$ at $\Delta = 4$ (**contradicted** by $H_3 / G_3$, which is both $C_6$-free and $P_8$-free with $\omega'_2 = 11$) and $\mathbf{15}$ at $\Delta = 5$.
- **Theorem 4.1.7 (p. 58):** Exact $C_4$-free bound $\omega(L(G)^2) \le 3(\Delta - 1)$ for $\Delta > 3$ ($9$ at $\Delta=4$, $12$ at $\Delta=5$).
- **Theorem 4.1.9 (pp. 58–59):** $P_{k_{\text{th}}+3}$-free ($\Delta \ge 2$) $\implies \le k_{\text{th}}(\Delta - 1) + 2$; $\{C_{l+1}, C_{l+2}, C_{l+3}\}$-free ($l \ge 3$) $\implies \le l(\Delta - 1) + 2$. Same as Theorem 20 above ($17$ at $\Delta=4$, $22$ at $\Delta=5$ for $P_8$-free / $\{C_6, C_7, C_8\}$-free).
- **Conjecture 4.1.11, bound (4.1), and Lemma 4.1.12 (pp. 59–60, 74–75):** Conjectures bipartite $C_{2k}$-free $\le k\Delta + 1 - k$ and bipartite $P_{2k+1}$-free $\le k\Delta + 1 - k$ ($k \ne \Delta$) or $k\Delta$ ($k = \Delta$). **Lemma 4.1.12 proves the exact values only for $k = 2$** (bipartite $C_4$-free or $P_5$-free $\implies \le 2\Delta - 1$, except $\Delta = k = 2$ with $C_4$ gives $4$) **and trivially for $k \ge \Delta + 1$** (where $\Delta^2 \le k\Delta + 1 - k$). Combined with Lemma 4.1.14 ($\{C_3, C_5\}$-free reduction), this yields exact $\max \omega'_2 = 2\Delta - 1$ for all $\{C_3, C_4, C_5\}$-free graphs (girth $\ge 6$).
- **Section 4.1.3 (Hadwiger number, Thm. 4.1.16 & Lem. 4.1.18, pp. 60–62; published in [`arXiv:1905.06031`](https://arxiv.org/abs/1905.06031) / *JGT* 2022):** $K_k$-minor-free $\implies \omega'_2 \le (k-1)\Delta$ for $1 \le k \le (\Delta+1)/2$, or $(k-1)(2\Delta - 1)$ unconditionally. Does not apply to $C_6$-free graphs (which need not be $K_k$-minor-free for small $k$, since $K_k$ minors can be realized with subdivided edges avoiding $C_6$; and even for $K_5$-minor-free graphs the condition $\Delta \ge 2k - 1 = 9$ fails at $\Delta \in \{4, 5\}$).
- **Small-$\Delta$ exact values in Ch. 4 for non-bipartite $C_{2k}$-free ($k \ge 3$) or $P_k$-free ($k \ge 7$):** **None.**

*(Note also: François Pirot's 2019 PhD thesis `tel-02461448`, *Colouring sparse graphs*, downloaded and scanned completely in `/tmp/strc6pw2/pirot_thesis.txt`, does not contain the `1903.06087` strong-clique chapter; its Chapter 2 studies distance-$t$ chromatic index/number and conduits.)*

---

### 3. Cho–Choi–Kim–Park (`2003.10139` / *JGT* 98(2):326–341, 2021)

All 861 lines of [Main_2020_3_22.tex](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex) were audited.

- **Conjecture 5 (`conj:general`, L181–188):** Restates Conjecture 7 for $\Delta(G) \ge 1$ as $\omega_S(G) \le (2k-1)\Delta(G) - \binom{2k-1}{2} = (2k-1)(\Delta(G) - k + 1)$. Explicitly notes only $k = 2$ fails (via $C_5$ at $\Delta = 2$) and writes *"For other values of $k$, Conjecture 5 seems plausible."* Predicts $\mathbf{10}$ at $(k=3, \Delta=4)$ (**contradicted** by $H_3$) and $\mathbf{15}$ at $(k=3, \Delta=5)$.
- **Theorem 1.3 (`thm:conj:biparite`, L218–220):** For $k \ge 2$, any $C_{2k}$-free **bipartite** graph with $\Delta \ge 1$ satisfies $\omega_S(G) \le k\Delta - (k-1)$ (exact, sharp via $K_{k-1,\Delta}$ with $\Delta - k + 1$ pendant edges on one vertex in the $\Delta$-part). At $k = 3$: **$\mathbf{10}$** at $\Delta = 4$, **$\mathbf{13}$** at $\Delta = 5$. **Does not apply** to non-bipartite $C_6$-free graphs.
- **Theorem 1.4 (`thm:main:coro`, L226–240):** Strengthens Theorem 1.3 to $\{C_5, C_{2k}\}$-free ($k \ge 4$) and $\{C_3, C_5, C_{2k}\}$-free ($k \in \{2, 3\}$). At $k = 3$, requires forbidding $C_3$ and $C_5$ in addition to $C_6$ ($\mathbf{10}$ at $\Delta=4$, $\mathbf{13}$ at $\Delta=5$). Explicitly observes (L237–240) that forbidding $C_3$ is necessary for $k \in \{2, 3\}$ via the hairy clique $K_{k+1}$ (hairy $K_4$ is $\{C_5, C_6\}$-free with $\omega_S = 4\Delta - 6 = 10$ at $\Delta=4$ and $14$ at $\Delta=5$).
- **Lemma 3.2 (`lem:H:has:triangle`, L515–534):** If $G$ is $C_5$-free and a maximum strong clique $H$ contains a triangle, then $\omega_S(G) \le 4\Delta - 3$. Combined with Lemma 3.1 + Theorem 1.3, $\{C_5, C_6\}$-free graphs satisfy $\omega_S(G) \le 4\Delta - 3$ ($\mathbf{13}$ at $\Delta=4$, $\mathbf{17}$ at $\Delta=5$) — still strictly above $11$ and $15$ AND requiring $C_5$-freeness.
- **Lemma 4.3 (`lem:matching`, L635–802):** Any matching $M$ forming a strong clique of size $2m \ge 6$ forces a $C_{2m}$ in $G$ (hence $\alpha'(H) \le 2k - 1 = 5$ for $C_6$-free graphs).
- **Theorem 1.5 (`thm:general`, L246–248, proof L807–838):** For $k \ge 3$ and any $C_{2k}$-free graph with $\Delta \ge 1$,
  $$\omega_S(G) \le (2k-1)\Delta(G) + (2k-1)^2.$$
  - *At $k = 3, \Delta = 4$:* $5(4) + 25 = \mathbf{45}$.
  - *At $k = 3, \Delta = 5$:* $5(5) + 25 = \mathbf{50}$.
  - *(Note: inside the proof at L834, using $D \le \min(2m, \Delta) = \Delta$ for $\Delta \le 2m = 10$ gives $m\Delta + mD/2 \le \frac{3}{2}(2k-1)\Delta = 30$ at $\Delta=4$ and $37$ at $\Delta=5$, which Remark 1 improves slightly.)*
- **Remark 1 (L839–850 — the sole small-$\Delta$ remark in the paper):** For $\Delta(G) \le 12k - 8$ (at $k = 3$: $\Delta \le 28$),
  $$\omega_S(G) \le \frac{(2k-1)(4\Delta(G) + 1)}{3}.$$
  - *At $k = 3, \Delta = 4$:* $\lfloor \frac{5(4\cdot 4 + 1)}{3} \rfloor = \lfloor \frac{85}{3} \rfloor = \lfloor 28.333\ldots \rfloor = \mathbf{28}$ (**not** $\le 11$; indeed worse than the trivial bound $25$ and general bounds $21, 20$).
  - *At $k = 3, \Delta = 5$:* $\lfloor \frac{5(4\cdot 5 + 1)}{3} \rfloor = \lfloor \frac{105}{3} \rfloor = \mathbf{35}$ (**not** $\le 15$; worse than Faron–Postle's $33$ and Kumar–Mohar–Pragada's $32$).
- **Any other small-$\Delta$ results or remarks in `2003.10139`:** **None.**

---

### 4. Strong Clique & Strong Chromatic Index Results for $\Delta = 4$ (and $\Delta = 5$) and Girth / Cycle-Restricted Classes

1. **Chung–Gyárfás–Tuza–Trotter (1990)** (*Discrete Math.* 81(2):129–135): Maximum number of edges in a $2K_2$-free graph (i.e., $L(G)^2$ is a complete graph) with maximum degree $\Delta$ is $\frac{5}{4}\Delta^2$ ($\Delta$ even) and $\frac{5\Delta^2 - 2\Delta + 1}{4}$ ($\Delta$ odd), uniquely attained by blow-ups of $C_5$. Evaluates to **$\mathbf{20}$** at $\Delta = 4$ and **$\mathbf{29}$** at $\Delta = 5$. Note: the extremal $C_5$ blow-up $C_5^{(2)}$ for $\Delta = 4$ is **not** $C_6$-free (with parts $V_i = \{v_{i,1}, v_{i,2}\}$, $v_{1,1} v_{2,1} v_{3,1} v_{2,2} v_{1,2} v_{5,1} v_{1,1}$ is a $6$-cycle). Does not imply $\le 11$ or $\le 15$.
2. **Faudree–Gyárfás–Schelp–Tuza (1989, *Discrete Math.* 78:83–87; 1990, *Ars Combin.* 29B:205–211):** Proved $\omega'_2(G) \le \Delta^2$ for bipartite graphs ($\mathbf{16}$ at $\Delta=4$, $\mathbf{25}$ at $\Delta=5$); $\chi'_s(G) \le \Delta^2$ when all cycle lengths are divisible by $4$ (bipartite $C_6$-free, still $16, 25$); $\chi'_s(G) \le 4\Delta + 4$ for planar graphs ($\mathbf{20}$ at $\Delta=4$, $\mathbf{24}$ at $\Delta=5$).
3. **Horák (1990) / Cranston (2006, [`math/0601623`](https://arxiv.org/abs/math/0601623), *Discrete Math.* 306:2772–2778) / Huang–Santana–Yu (2018, [`1806.07012`](https://arxiv.org/abs/1806.07012), *EJC* 25(3):#P3.31):** General strong chromatic index bounds for $\Delta \le 4$: $\chi'_s(G) \le 23$ (Horák), $\le 22$ (Cranston), $\le 21$ (HSY). Full `.tex` sources of Cranston (2006) and HSY (2018) were grepped: both reduce a minimal counterexample to $4$-regular graphs of girth $\ge 6$ (Cranston also proves $\chi'_s \le 21$ for $4$-regular girth $3$ and notes $2\Delta^2 - 3\Delta + 2$ for $\Delta$-regular girth $\ge 6$, giving $22$ at $\Delta=4$ and $37$ at $\Delta=5$). Neither paper treats strong cliques or $C_6$-free graphs.
4. **Sparse $\Delta = 4$ coloring bounds — Bensmail–Bonamy–Hocquard (2015, *ENDM* 49:773–778) & Lv–Li–Yu (2018, *DAM* 235:142–153):** For $\Delta = 4$, Lv–Li–Yu prove $\chi'_s(G) \le 20, 19, 18, 17, 16$ when $\mathrm{mad}(G) < \frac{51}{13}, \frac{15}{4}, \frac{18}{5}, \frac{7}{2}, \frac{61}{18}$, respectively. Even the tightest gives $16 > 11$ and requires strict maximum average degree bounds (general $C_6$-free $\Delta = 4$ graphs can have $\mathrm{mad} = 4$, e.g. $K_5$).
5. **Śleszyńska-Nowak (2016, [`1504.06585`](https://arxiv.org/abs/1504.06585), *Discrete Math.* 339(5):1551–1556; full `.tex` read):** Proves $\omega(L(G)^2) \le \frac{3}{2}\Delta^2$ ($\mathbf{24}$ at $\Delta=4$, $\mathbf{37}$ at $\Delta=5$), gives a new proof of bipartite $\Delta^2$, and deduces $\chi'_{fs}(G) \le \frac{7}{4}\Delta^2$. No forbidden-cycle or small-$\Delta$ results.
6. **Dębski et al. (all strong-clique / strong-coloring papers audited):**
   - **Dębski–Grytczuk–Śleszyńska-Nowak (2015, *IPL* 115:326–330) & Wang (2014, *Discrete Math.*):** $k$-degenerate graphs ($\chi'_s \le (4k-2)\Delta - 2k^2 + 1$; for $4$-degenerate $\Delta = 4$ this is $25$, for $5$-degenerate $\Delta = 5$ this is $40$).
   - **Dębski–Junosza-Szaniawski–Śleszyńska-Nowak (2020, *DAM* 284:53–60):** Claw-free $\chi'_s \le 1.125\Delta^2 + \Delta$ ($22$ at $\Delta=4$, $33$ at $\Delta=5$); $K_{1,t}$-free ($t \ge 4$) $\le (2 - \frac{1}{t-2})\Delta^2$; unit disk graphs $\le 1.625\Delta^2$.
   - **Dębski–Śleszyńska-Nowak (2021, *Graphs Combin.* 37(6):2581–2593):** Claw-free strong cliques $\omega'_2(G) \le \Delta^2 + \frac{1}{2}\Delta$ ($\mathbf{18}$ at $\Delta=4$, $\mathbf{27}$ at $\Delta=5$; claw-free only).
   - **Śleszyńska-Nowak–Dębski (2019, *Acta Math. Univ. Comen.* 88(3):1057–1061, full PDF read; journal version *SIDMA* 35(4):3017–3029, 2021):** For $t$-strong cliques: general $\le 1.75\Delta^t + O(\Delta^{t-1})$; bipartite $\le \Delta^t + O(\Delta^{t-1})$; $K_{1,r}$-free; and **Theorem 6 (large girth):** if $\mathrm{girth}(G) \ge 2t + 2x + 1$ ($t \ge 2$, $0 \le x \le \lfloor t/2 \rfloor - 1$), then $\omega(L(G)^t) \le 2^{t+2}\Delta^{t-x-1}$. At $t = 2, x = 0$ (girth $\ge 5$), this gives $16\Delta$ ($\mathbf{64}$ at $\Delta=4$, $\mathbf{80}$ at $\Delta=5$). Moreover, p. 1060 explicitly states: *"Throughout this paper we always assumed that the maximum degree $\Delta$ is large enough, disregarding small cases."*
   - **Dębski–Śleszyńska-Nowak (2022, *Eur. J. Combin.* 102:103507):** Circle graphs $\omega'_2(G) \le \frac{5}{4}\Delta^2$ ($\mathbf{20}$ at $\Delta=4$, $\mathbf{31}$ at $\Delta=5$; circle graphs only).
7. **Kumar–Mohar–Pragada (Jul 2026, [`arXiv:2607.02698`](https://arxiv.org/abs/2607.02698); full 609-line [line_graph.tex](file:///workspace/research/STRC6/sources/2607.02698/line_graph.tex) read):**
   - **Theorem 1.5:** For any graph $G$ and bipartite subgraph $H \subseteq G$ with $E(H)$ a strong clique in $G$, $|E(H)| \le \frac{620}{1987}\sigma_G(H)^2$.
   - **Corollary 1.6:** For every graph $G$, $\omega(L(G)^2) \le \frac{2607}{1987}\Delta(G)^2 < \frac{21}{16}\Delta(G)^2$.
   - **Exact value at $\Delta \le 4$:** $\frac{2607}{1987}\cdot 16 = \frac{41712}{1987} = 20.99245\ldots < 21 \implies \omega(L(G)^2) \le \mathbf{20}$, matching $C_5^{(2)}$ and settling $\max_{\Delta \le 4} \omega(L(G)^2) = 20$ for general graphs (highlighted on `erdosproblemaday.com/day/149-degree4-strong-clique-20`, Aug 11, 2026).
   - **Value at $\Delta = 5$:** $\lfloor \frac{2607}{1987}\cdot 25 \rfloor = \lfloor 32.8007\ldots \rfloor = \mathbf{32}$.
   - **Forbidden cycles:** Not studied (cites `1903.06087` and `2003.10139` only in passing on L104).
8. **Girth-restricted, bipartite, planar, and small-$\Delta$ exact strong-clique values in the literature:**
   - **Girth $\ge 6$ (and hence girth $\ge 7$):** Every graph with girth $\ge 6$ is $\{C_3, C_4, C_5\}$-free. Combining Cames van Batenburg's 2018 thesis Lemma 4.1.14 (= `1903.06087` Lemma 22: $\{C_3, C_5\}$-free reduces to bipartite) with Lemma 4.1.12 (= `2003.10139` Thm. 1.3 at $k=2$: bipartite $C_4$-free $\implies \omega'_2 \le 2\Delta - 1$), **every graph with girth $\ge 6$ (in particular girth $\ge 7$) satisfies $\omega'_2(G) \le 2\Delta - 1$**, sharp for the double star ($\mathbf{7}$ at $\Delta = 4$, $\mathbf{9}$ at $\Delta = 5$).
   - **Girth $\ge 5$ ($\{C_3, C_4\}$-free):** $C_4$-free Theorem 8(i) gives $\omega'_2 \le 3(\Delta - 1)$ for $\Delta \ge 4$ ($\mathbf{9}$ at $\Delta=4$, $\mathbf{12}$ at $\Delta=5$).
   - **Planar girth $\ge 7$:** Hudák–Lušar–Soták–Škrekovski (2014) prove $\chi'_s(G) \le 3\Delta$ ($\mathbf{12}$ at $\Delta=4$, $\mathbf{15}$ at $\Delta=5$); Wang–Zhao (2018) prove planar $\Delta \ge 4$, girth $\ge 10\Delta - 4$ ($g \ge 36$ at $\Delta = 4$) $\implies \chi'_s \le 2\Delta - 1$. Both are planar + high-girth only.
   - **Bipartite $C_{2k}$-free & $\{C_3, C_5, C_{2k}\}$-free ($k \in \{2, 3\}$):** Exact maximum $k\Delta - (k-1)$ (Cho–Choi–Kim–Park 2021, Thms. 1.3–1.4(ii)): at $k = 3$, **$\mathbf{10}$** ($\Delta=4$) and **$\mathbf{13}$** ($\Delta=5$).
   - **$C_4$-free ($\Delta \ge 4$):** Exact maximum $3(\Delta - 1)$ (CvBKP 2020, Thm. 8(i)): **$\mathbf{9}$** ($\Delta=4$), **$\mathbf{12}$** ($\Delta=5$).
   - **General $\Delta \le 3$:** Exact maximum $\omega'_2 = \chi'_s = 10$ (Andersen 1992; Horák–He–Trotter 1993; bipartite $\Delta=3$: $9$, Steger–Yu 1993).
   - **Asymptotic $C_{2k}$-free / $K_{t,t}$-free strong chromatic index:** Mahdian (2000, $C_4$-free), Vu (2002, fixed bipartite $H$), Bi–Bradshaw–Dhawan–Xu (`arXiv:2603.15207`, Mar 2026, $K_{t,t}$-free: $\chi'_s \le (1 + o(1))\Delta^2 / \ln \Delta$). Purely asymptotic for large $\Delta$; irrelevant to $\omega'_2$ at $\Delta \in \{4, 5\}$.
   - **Conclusion for §4:** No exact value for non-bipartite $C_{2k}$-free ($k \ge 3$) strong cliques exists in the literature for **any** $\Delta \ge 3$.

---

### 5. Computer Searches, Databases, Surveys, and Online Trackers

1. **House of Graphs (`https://houseofgraphs.org`):**
   - Directly queried `GET /api/invariants` (2026-11-28): all **52** tracked invariants were parsed and inspected (lines 47–99 of scratch log). House of Graphs tracks `Chromatic Number`, `Clique Number`, `Chromatic Index`, `Girth`, `Circumference`, `MaxDeg`, `LengthOfLongestInducedCycle`, etc., but does **not** track strong clique number $\omega(L(G)^2)$, strong chromatic index $\chi'_s(G)$, or $2K_2$-free / edge-diameter-2 invariants.
   - Public API search endpoints (`/api/graphs/search`, `/api/meta-directory`) returned HTTP 401 (login required; respected read-only no-login rule); web searches for `"House of Graphs"` combined with `"strong clique"`, `"strong chromatic"`, `"2K2-free"`, `"square of line graph"` returned zero relevant entries or meta-directory lists.
2. **OEIS (`https://oeis.org`):**
   - Queried the OEIS JSON search endpoint (`fmt=json`) on 2026-11-28 for:
     - `"strong clique"`, `"strong chromatic index"`, `"strong edge-coloring" OR "strong edge coloring"`, `"2K_2-free" OR "2K2-free"`, `1,2,5,10,20,29`: **0 results** (`null`).
     - `"L(G)^2"`, `strong edge`, `Nesetril`, `Faudree`, `2K2`, `strong chromatic`, `1,2,5,8,11,15`, `1,2,5,9,11,15`, `2,5,8,11,15`: only unrelated sequences (e.g., invisible forests A325602, Moebius ladder subgraphs A020866, Ramsey numbers A389310, analytic/number-theoretic coincidences A376960 / A067568 / A329604).
   - **Zero** OEIS sequences tabulate strong clique numbers or $C_6$-free strong clique maxima.
3. **Theses & arXiv Papers Enumerating Strong Cliques in Small-Degree Graphs:**
   - **Cames van Batenburg PhD thesis (2018):** Purely analytical; no computer search.
   - **Pirot PhD thesis (`tel-02461448`, 2019):** Does not cover `1903.06087` or strong cliques at $\Delta = 4, 5$.
   - **Mahdian MSc thesis (Univ. of Toronto, 2000; full 89-page PDF inspected):** Purely theoretical survey + probabilistic $C_4$-free coloring; no computer search or $C_6$-free strong clique results.
   - **Cambie–Cames van Batenburg–de Joannis de Verclos–Kang (`2103.11898`, *SIDMA* 2022; full `.tex` inspected):** Proves $h_3(3) = 23$ via manual BFS case analysis; Proposition 2.4 (`substrong`) illustrates a $\Delta = 4, t = 2$ graph (not $C_6$-free, and only for the weaker single-vertex condition). No enumeration of $C_6$-free strong cliques.
   - **Computational graph-generation literature (Brinkmann, Goedgebeur, Meringer, Exoo):** Web and database searches found no computer enumeration of strong cliques in small-degree $C_6$-free graphs.
4. **Cranston Dynamic Survey DS25 (`arXiv:2210.05915`, latest revision dated May 29, 2026: `squares-survey-new_E-JC-ver2a.tex`):**
   - Full Section 4 (`Strong Edge Coloring`, L1745–2486) and all survey tables (L1257, L1363, L2417–2429) were read directly.
   - All tables in DS25 concern $\chi(G^2)$ for planar graphs of given girth (Section 3) or $\chi^s(G)$ for planar/bounded-$\mathrm{mad}$ graphs (Section 4.3, p. 41: girth $\ge 3, 7, 10\Delta-4$; $\mathrm{mad} < 3, \frac{26}{9}, \frac{8}{3}$). There are **no tables** of strong clique values $\omega^s(G)$.
   - Section 4.1 (L1843–1855) explicitly lists **Conjecture `\ref{CvBKP-conj}`** (*"If $G$ is $C_{2k}$-free with $\Delta \ge \max\{4, 2k-2\}$, then $\omega^s(G) \le (2k-1)(\Delta - k + 1)$"*) as **OPEN** as of May 29, 2026, citing only `CvBKP` ($k=2$) and `CCKP2` ($O(k^2)$ additive error; exact bipartite bound $k(\Delta-1)+1$). Notice this 2026 survey still states the falsified $\Delta = 4 \implies \le 10$ case as open!
5. **`erdosproblems.com/149` & `/forum/thread/149` (fresh GET 2026-11-28):**
   - Problem page last edited 10 April 2026; 0 proof expositions, 0 proof claims, 4 comments (new comments suspended).
   - **Wouter Cames van Batenburg (`Wouter CvB`, 28 Oct 2025):** *"For cliques, a similar effect occurs; if you exclude a fixed even cycle from $G$, the best possible upper bound on $\omega(L(G)^2)$ becomes linear in $\Delta$, rather than quadratic, see e.g. Cho, Choi, Kim and Park (2021)."* Confirms no post-2021 exact $C_6$-free strong-clique bound was known to the coauthor.
   - **Also checked:** `erdosproblemaday.com/problem/149` and `/day/149-degree4-strong-clique-20` (Aug 11, 2026 write-up): covers only the general $\Delta \le 4$ exact value $\Omega_4 = 20$ via Kumar–Mohar–Pragada (Jul 2026), with zero mention of $C_6$-free graphs. Also checked **Douglas B. West's Strong Edge-Coloring open problems page** (`dwest.web.illinois.edu/openp/strongedge.html`): covers classical conjectures through 2008 only.
6. **`lefttosolve.com` & `isitsolved.com` (fresh read-only GETs 2026-11-28):**
   - `lefttosolve.com`: Zero problems matching `1903.06087`, `2003.10139`, $C_6$-free strong cliques, or Conjecture 7 (`q=strong+clique` returns 13 unrelated items; `q=C6-free` returns only `Erdos596`). Note `erdos-149` is marked solved solely due to an unrelated Lean formalization bug (`open-math-agents#12588`, $\Delta = 0, V = \mathrm{Unit}$, audited in [PRIOR_WORK.md](file:///workspace/research/STRC6/PRIOR_WORK.md#L125)).
   - `isitsolved.com`: Zero results for `C6-free`, `1903.06087`, `2003.10139`, and `Faron Postle`; `q=strong+clique` returns only unrelated entries (`IIS-O-0075` planted clique, `IIS-O-5296` strong perfect graphs, `IIS-O-5202` Reed's conjecture, etc.).

---

### 6. Dedicated Check for $\Delta = 5$, $C_6$-Free Bound $15$

- **Status:** **`NEW` (OPEN — neither known nor implied).**
- **Conjectured value:** $(2k-1)(\Delta - k + 1) = 5(5 - 3 + 1) = \mathbf{15}$ (Conjecture 7 of `1903.06087`, Conjecture 5 of `2003.10139`, Conjecture 4.1.8 of Cames van Batenburg's 2018 thesis, and Conjecture `\ref{CvBKP-conj}` of Cranston DS25 May 2026). This is the first case of the repaired threshold $\Delta \ge 2k - 1 = 5$ where the hairy clique ($K_5$ with one pendant edge per vertex) and the twin-extension $G_3^{(1)}$ tie at $15$ (see [PRIOR_WORK_ERRATA.md](file:///workspace/research/STRC6/PRIOR_WORK_ERRATA.md)).
- **Best proved upper bounds applicable to all $C_6$-free graphs with $\Delta \le 5$:**
  1. **Kumar–Mohar–Pragada (Jul 2026, general):** $\lfloor \frac{2607}{1987}\cdot 25 \rfloor = \mathbf{32}$.
  2. **Faron–Postle (2019, general):** $\lfloor \frac{4}{3}\cdot 25 \rfloor = \mathbf{33}$.
  3. **Cho–Choi–Kim–Park (2021, Remark 1, $C_6$-free):** $\frac{5(4\cdot 5 + 1)}{3} = \mathbf{35}$.
  4. **Śleszyńska-Nowak (2016, general):** $\lfloor \frac{3}{2}\cdot 25 \rfloor = \mathbf{37}$.
  5. **Cho–Choi–Kim–Park (2021, Thm. 1.5, $C_6$-free):** $5(5) + 25 = \mathbf{50}$.
  6. **Cames van Batenburg–Kang–Pirot (2020, Thm. 8(ii), $C_6$-free):** $90(4) = \mathbf{360}$ (intermediate proof bound: $257$).
- **Stronger cycle-exclusion classes at $\Delta = 5$ (none covers general $C_6$-free):** $\{C_6, C_7, C_8\}$-free $\le 22$ (CvBKP Thm. 8(iii)); $\{C_5, C_6\}$-free $\le 17$ (CCKP Lem. 3.2 + Thm. 1.3); $\{C_3, C_5, C_6, C_8\}$-free $\le 15$ (CvBKP Thm. 10); bipartite $C_6$-free or $\{C_3, C_5, C_6\}$-free $\le 13$ (CCKP Thm. 1.3–1.4(ii)); $C_4$-free $\le 12$ (CvBKP Thm. 8(i)); girth $\ge 6$ $\le 9$.
- **Gap:** A proof of $\omega'_2(G) \le 15$ for $C_6$-free $\Delta \le 5$ would improve the best known bound from $32$ down to the sharp value $15$ and constitute the first settled case of Conjecture 7 for any $k \ge 3$ and $\Delta \ge 2k - 1$.

---

## 7. Confidence & Caveats

- **Confidence:** **High** for `NEW` on both targets ($C_6$-free $\Delta \le 4 \implies \max \omega'_2 = 11$, and $C_6$-free $\Delta \le 5 \implies \max \omega'_2 = 15$). Every primary paper in the strong-clique lineage (Śleszyńska-Nowak 2016, Faron–Postle 2017/2019, Cames van Batenburg thesis 2018, CvBKP 2019/2020, CCKP 2020/2021, Cambie et al. 2021/2022, Cranston DS25 May 2026 revision, Kumar–Mohar–Pragada Jul 2026) was read directly from source `.tex` or open-access PDF, and the coauthor (Cames van Batenburg, Oct 2025) and survey author (Cranston, May 2026) independently confirm no resolution existed.
- **Caveats:**
  1. **Paywalled journal PDFs:** Six secondary journal papers (*JGT* 2019 Faron–Postle published PDF, *DMAA* 2019 Deng–Yu–Zhou survey, *Graphs Combin.* 2021 Dębski–Śleszyńska-Nowak claw-free, *EJC* 2022 Dębski–Śleszyńska-Nowak circle graphs, *DAM* 2018 Lv–Li–Yu, *Discrete Math.* 2022 Xu–Zhang) were verified via abstracts, Crossref/Semantic Scholar/OpenAlex metadata, arXiv preprints (where available, e.g. `1708.02264`), and Cranston's DS25 (May 2026) rather than behind-paywall PDFs.
  2. **House of Graphs authenticated endpoints:** Public `/api/invariants` confirmed strong clique / strong chromatic index are not among HoG's 52 invariants, but `/api/graphs/search` and `/api/meta-directory` returned HTTP 401 (login required) and were not accessed.
  3. **Unindexed private work:** Unpublished manuscripts, theses, or code repositories not indexed by arXiv, HAL, OpenAlex, Semantic Scholar, Crossref, OEIS, or Google search as of 2026-11-28 cannot be categorically excluded.

---

## 8. Complete Search Log (2026-11-28, UTC / PST)

All operations were read-only (`GET` / search) executed on **2026-11-28** (03:00–03:12 PST / 11:00–11:12 UTC); scratch downloads and raw JSON/text outputs archived under `/tmp/strc6pw2/`.

| # | Database / Source | Exact Query / Endpoint / File | Date (UTC) | Key Finding |
|---:|---|---|---|---|
| 1 | Local Primary Sources | Read [strongclique_subm.tex](file:///workspace/research/STRC6/sources/1903.06087/strongclique_subm.tex) (full 1,002 L), [hal_04245515.pdf](file:///workspace/research/STRC6/sources/hal_04245515.pdf), [cvb_thesis.pdf](file:///workspace/research/STRC6/sources/cvb_thesis.pdf) Ch. 4 (pp. 55–82), [Main_2020_3_22.tex](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex) (full 861 L), [line_graph.tex](file:///workspace/research/STRC6/sources/2607.02698/line_graph.tex) (full 609 L) | 2026-11-28 | Verified exact formulas and evaluations of every theorem, lemma, conjecture, and remark in CvBKP (2020), CvB thesis (2018), CCKP (2021), and KMP (2026) |
| 2 | arXiv `e-print` GETs | Downloaded & read full `.tex` of `1708.02264` (Faron–Postle; confirmed `1708.07535` is unrelated astrophysics), `1504.06585` (Śleszyńska-Nowak), `math/0601623` (Cranston 2006), `1806.07012` (HSY 2018), `2210.05915` (Cranston DS25 **May 29, 2026** revision), `1810.06704` (Bonamy–Perrett–Postle), `2603.15207` (Bi–Bradshaw–Dhawan–Xu 2026), `1609.08646` (CvBK), `1905.06031` (Hadwiger), `2103.11898` (Cambie et al.) | 2026-11-28 | Confirmed zero small-$\Delta$ $C_6$-free strong clique bounds in any of these papers; confirmed DS25 May 2026 still lists Conj. `\ref{CvBKP-conj}` ($\Delta \ge \max\{4, 2k-2\}$) as open |
| 3 | Open-Access PDFs / HAL | `iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/download/1258/762` (Śleszyńska-Nowak–Dębski AMUC 2019), `theses.hal.science/tel-02461448/document` (Pirot 2019 thesis), `utoronto.scholaris.ca/.../db30068f-...` (Mahdian 2000 MSc thesis), HAL API queries (`Pirot Colouring sparse graphs`, `Maxime Faron`, `"strong clique"`) | 2026-11-28 | Verified Dębski–SN Thm. 6 girth bound ($16\Delta$ at $t=2, g\ge 5$) & explicit small-$\Delta$ disclaimer; confirmed Pirot & Mahdian theses have no $C_6$-free strong clique bounds |
| 4 | OpenAlex API | `works/doi:10.1002/jgt.22452`, `author.id:A5012423634` (Maxime Faron: 1 work), `author.id:A5073051457` (Luke Postle: 50 related works), `cites:W2913253550` (15 citing works of Faron–Postle), searches for `Sleszynska-Nowak`, `Chung Gyarfas Tuza Trotter 2K2-free`, `strong clique` | 2026-11-28 | Exhaustively enumerated Faron, Postle, Śleszyńska-Nowak, and citing works of Faron–Postle; none imply $\le 11$ ($\Delta=4$) or $\le 15$ ($\Delta=5$) |
| 5 | Crossref & Semantic Scholar APIs | DOIs `10.1002/jgt.22452`, `10.1007/s00373-021-02379-6`, `10.1137/21m1406970`, `10.1016/j.ejc.2022.103507`, `10.1016/j.dam.2020.03.024`, `10.1142/s1793830919500629`, `10.1016/j.disc.2022.112961`, `10.1002/jgt.23125` *(note: arXiv query API returned HTTP 500 and S2 keyword search hit HTTP 429; resolved via OpenAlex + Crossref + S2 DOI lookup + web search)* | 2026-11-28 | Confirmed JGT 2019 Faron–Postle abstract matches `1708.02264`; extracted exact bounds of Dębski–SN (2020, 2021a, 2021b, 2022), Deng–Yu–Zhou (2019), Xu–Zhang (2022), Cranston–Yu (2024) |
| 6 | OEIS API (`oeis.org/search?fmt=json`) | 14 queries: `"strong clique"`, `"strong chromatic index"`, `"strong edge-coloring" OR "strong edge coloring"`, `"L(G)^2"`, `"2K_2-free" OR "2K2-free"`, `1,2,5,10,20,29`, `1,2,5,8,11,15`, `1,2,5,9,11,15`, `2,5,8,11,15`, `strong edge`, `Nesetril`, `Faudree`, `2K2`, `strong chromatic` | 2026-11-28 | Zero OEIS sequences for strong clique numbers or $C_6$-free strong clique maxima |
| 7 | House of Graphs (`houseofgraphs.org`) | `GET /api/invariants` (all 52 invariants); `GET /api/graphs/search` & `/api/meta-directory` (HTTP 401 — login required, skipped per read-only rules) | 2026-11-28 | Confirmed strong clique number and strong chromatic index are not among HoG's 52 tracked invariants |
| 8 | Trackers & Problem Lists (fresh GETs) | `erdosproblems.com/149`, `erdosproblems.com/forum/thread/149`, `erdosproblemaday.com/problem/149`, `erdosproblemaday.com/day/149-degree4-strong-clique-20`, `dwest.web.illinois.edu/openp/strongedge.html`, `lefttosolve.com/api/problems?q=...` (`strong clique`, `C6-free`, `erdos-149`), `isitsolved.com/api/search?q=...` (`strong clique`, `C6-free`, `1903.06087`, `2003.10139`, `Faron Postle`) | 2026-11-28 | Zero prior statements or claims of $C_6$-free $\Delta \in \{4, 5\}$ exact strong clique bounds; confirmed Wouter CvB's Oct 2025 comment and Aug 2026 `erdosproblemaday` partial write-up (general $\Delta \le 4 \implies 20$) |
| 9 | Web Search (24 targeted queries) | Queries covering Faron–Postle (`10.1002/jgt.22452`, Ore-degree, stability, small $\Delta$), Postle strong clique/chromatic, Kumar–Mohar–Pragada ($\Delta=4 \implies 20$), Chung–Gyárfás–Tuza–Trotter ($2K_2$-free), Śleszyńska-Nowak, Dębski et al. (`t-strong cliques`, `claw-free`, `circle graphs`, `K_{1,t}-free`, AMUC 2019), Deng–Yu–Zhou survey, Xu–Zhang $P_5$-free, Faudree–Gyárfás–Schelp–Tuza, girth $\ge 7$ at $\Delta \in \{4, 5\}$, $C_6$-free at $\Delta \in \{4, 5\}$ (`11`, `15`), Pirot thesis, House of Graphs, OEIS, and computer searches (`nauty`/`geng`/Brinkmann/Goedgebeur/Meringer/Exoo) | 2026-11-28 | Confirmed no prior statement, disproof, or computer enumeration of $C_6$-free $\max \omega'_2 = 11$ ($\Delta \le 4$) or $15$ ($\Delta \le 5$) |
