# Critique of Erdős Shortlist & #85 Structure Lemma

## 1. Structure Lemma for #85 ($C_4$-free on 49 vertices, $\delta \ge 7$)
**Verdict: All 8 claims are valid — no logical gap.**
- **$\Delta \le 8$:** For any $x$ of degree $d$, $G[N(x)]$ has $\Delta \le 1$ (else $C_4$ with $x$) and blocks $B_u = N(u)\cap N_2(x)$ are pairwise disjoint (else $C_4$ with $x$) with $|B_u| = \deg(u)-1-t_u \ge 5$ ($t_u := \deg_{N(x)}(u) \le 1$). Thus $49 \ge 1 + d + 5d = 1+6d$ (tighter: $1+7d-2\lfloor d/2\rfloor$), forcing $d \le 8$. (Connectivity is not needed.)
- **$\exists v$ with $\deg(v)=8$:** $\deg(x)\in\{7,8\}$ and $49\cdot 7 = 343$ is odd, so handshaking forces $k := |V_8|$ odd ($k\ge 1$).
- **$N(v)=4K_2$, $\deg(u)=7$, $|N_2(v)|=40 = \bigsqcup_8 B_u$ ($|B_u|=5$):** For $v\in V_8$, $49 \ge 1 + 8 + \sum_{u\in N(v)}(\deg(u)-1-t_u) \ge 9 + 8\cdot 5 = 49$, forcing equality everywhere: $V=\{v\}\cup N(v)\cup N_2(v)$, $t_u=1$, $\deg(u)=7$, $|B_u|=5$.
- **$\le 1$ neighbor per block (including own block):** Two neighbors $x,y\in B_u$ of $w\in N_2$ yield $C_4$ $u{-}x{-}w{-}y{-}u$ (valid even if $w\in B_u$, so each $G[B_u]$ is a matching + isolates).
- **Partner blocks anticomplete:** $uu'\in E(N(v))$ and $xy\in E(B_u,B_{u'})$ yield $C_4$ $u{-}u'{-}y{-}x{-}u$.
- **$\deg_{N_2}(w)\in\{6,7\}$:** $w\in B_u$ has unique neighbor $u$ in $\{v\}\cup N(v)$ and $R=\emptyset$, so $\deg_{N_2}(w)=\deg(w)-1\in\{6,7\}$.

**Important omissions (not gaps, but missed structure & runtime trap):**
1. Applying $\deg(N(v))=7$ to *every* $x\in V_8$: **$V_8$ is an independent set**, and every pair $x,y\in V_8$ has a **unique common neighbor** in $V_7$.
2. Every $u\in V_7$ has $d_{V_8}(u)\le 3$: each $x\in N(u)\cap V_8$ needs a distinct matched partner $p_x\in N(u)\cap V_7$ in $G[N(u)]$, so $2d_{V_8}(u)\le 7$.
3. Counting $n_i = |\{u\in V_7 : d_{V_8}(u)=i\}|$ gives $n_1 = 8k-2\binom{k}{2}+3n_3 \ge 0$ and $n_0 = 49-9k+\binom{k}{2}-n_3 \ge 0$, implying $k^2-39k+294\ge 0$ with $k\le 17$ odd, hence **$k\in\{1,3,5,7,9\}$** (and any $w\in V_8\cap B_u$ must have $\deg_{B_u}(w)=1$ and exactly 1 neighbor in each of the 6 non-partner blocks).
4. **Hardness trap:** 680 edge vars ($\binom{40}{2}-4\cdot 25$) is *not* a "small SAT problem" — the Oct 2026 UNSAT proof required hundreds of thousands of sub-CNFs and tens of TB of LRAT certificates.

## 2. Is $f(49)$ Already Known?
**YES — $f(49)=7$ is ALREADY PROVED AND FORMALLY CERTIFIED (Oct–Nov 2026)!** Do **not** spend session time on $f(49)$ expecting a new result.
- **Ramsey equivalence:** $R(C_4, K_{1,s}) \le N \iff$ every $C_4$-free $N$-vertex graph has $\Delta(\bar G)\ge s \iff \delta(G)\le N-1-s \iff f(N)\le N-s$. Thus $f(49)\le 7 \iff R(C_4,K_{1,42})\le 49$.
- **$\text{ex}(n,C_4)$ tables do not settle $n=49$:** Clapham–Flockhart–Sheehan (1989) reached $n\le 21$; Yuansheng–Rowlinson (1992) reached $n\le 31$; Afzaly–McKay / OEIS A006855 still only give $174 \le \text{ex}(49,C_4) \le 182$ (above the $\lceil 49\cdot 7/2\rceil = 172$ edges required by $\delta\ge 7$).
- **$R(C_4,K_{1,n})$ pre-2026:** Parsons (1975) proved $R(C_4,K_{1,n})\le n+\lfloor\sqrt{n-1}\rfloor+2$ (tight at $n=q^2$). Wu–Sun–Zhang–Radziszowski (2015, *Graphs Combin.* 31; *DAM* 186) settled small values through $n\le 33$ (and $n=37$, plus $q^2-2$ families). Boza (Sep 2024, arXiv:2409.12770; OEIS A006672) established $R(C_4,K_{1,41})=49$ (giving $f(48)=8$ via a 7-regular 48-vertex graph), leaving $R(C_4,K_{1,42})\in\{49,50\}$.
- **2026 resolution (scooped):**
  - **R. J. Walters et al. (Oct 2026, *"A Drop at Forty-Nine in Erdős Problem 85"*, `rjwalters.info`)** & **Hexagon preprint `hexagon:2611.00091` (Nov 2026)** (also tracked on `erdosproblemaday.com`) proved **$f(48)=8, f(49)=7, f(50)=8$** ($R(C_4,K_{1,42})=49$).
  - Proof split into strata $H_1,H_3,H_5,H_7$ by $|V_8|$: $H_3,H_5$ refuted in Lean 4; $H_1$ (13,351 CNFs) and $H_7$ (hundreds of thousands of CNFs) refuted by CaDiCaL/Kissat with multi-TB LRAT proofs checked by `cake_lpr`.

## 3. Top 2 Shortlist Targets & SAT Symmetry Breaking for #85
With #85 ($f(49)$) already solved and #944 heavily swept/formalized in 2026, the **top 2 targets from `SHORTLIST.md`** are:
1. **#902 (non-Cayley $S_4$-tournament on $n \le 66$):** Best asymmetric payoff. Prior Zenodo sweeps only ruled out *Cayley* tournaments (orders 47–65). Finding a *single* non-Cayley $S_4$-tournament on $n \le 66$ (e.g., 2-orbit / circulant+apex / Paley perturbation via local search or symmetry-restricted SAT) is constructive, trivially verifiable, and immediately improves $f(4)\le 67$.
2. **#628 (double-critical census at $n=13$, $k=6,7$):** Highest remaining finite-search odds (3%) on a small order ($n=13$) amenable to nauty + SAT; **first check `erdosproblemaday.com`** to confirm it has not been closed yet. *(Pure-theory fallback if avoiding compute races: **#1159**, bounded blocking sets in $PG(2,p)$, low sweep.)*

**SAT symmetry breaking for #85** (useful for small-$n$ validation or future open $R(C_4,K_{1,s})$ values; skeleton symmetry has size $4!\cdot 2^4\cdot (5!)^8 \approx 1.65\times 10^{19}$):
1. **Stratify by $k=|V_8|\in\{1,3,5,7,9\}$ & add forced clauses:** $V_8$ independent; $d_{V_8}(u)\le 3$ for $u\in V_7$; unique common neighbor for each pair in $V_8$; for $w\in N_2$: $\deg_{N_2}(w)\in\{6,7\}$ with $\le 1$ edge per block means every $w$ misses at most 1 of its 7 allowed blocks (in $H_1$, every intra-block isolate has **exact** degree 1 in all 6 non-partner blocks, and matched vertices miss exactly 1).
2. **Fix canonical intra-block matchings:** Each $G[B_u]$ has only 3 types ($0,1,2$ edges). Fix canonical edge slots ($\emptyset$, $\{01\}$, or $\{01,23\}$) with $V_8$ vertices placed at $\{0,2\}$, their $V_7$-partners at $\{1,3\}$, and isolates at the end.
3. **Break $S_4 \wr S_2$ across the 4 partner pairs:** Lex-sort the 4 pairs by $(|B_{u_i}\cap V_8|+|B_{u_i'}\cap V_8|, \max, e(B_{u_i})+e(B_{u_i'}), \max)$, and within each pair enforce $|B_{u_i}\cap V_8|\ge |B_{u_i'}\cap V_8|$ and $e(B_{u_i})\ge e(B_{u_i'})$ on ties.
4. **Pin one cross-block star + lex-leader residual:** Fix the neighbors of vertex $0\in B_{u_1}$ across the 6 non-partner blocks (at most 2–3 canonical orbit choices per block given its fixed matching type), then enforce row-lex ordering on remaining equivalent block vertices (e.g., isolates) or apply dynamic symmetry breaking (SMS / BreakID).
