Neon brainstorm/review (HP); not a proof; native review pending

# Critique of `PLAN.md` Shortlist (2-Core Box, <2 GB/job, 2-Week Horizon)

Overall verdict: The shortlist identifies genuinely famous problems, but **the probability estimates systematically over-rate crowded / GPU-swarmed targets (#1, #3, #8, #10, #12, #13) and under-rate clean combinatorial / SAT / structured-graph targets (#5, #11, plus several missing targets like $(k,g)$-cages, $\mathrm{PG}(8,3)$, and Grassl code cells)**. Moreover, two core attack hypotheses behind #1's `12%` rating have already been falsified (see `capset/RESULTS.md` and our exhaustive no-go proofs in `CAPSET_IDEAS.md`).

---

## 1. Probability Sanity-Check (All 13 Entries in `PLAN.md`)

| # | Problem | `PLAN.md` $P$ | Sanity-checked $P$ | Verdict | Why (with 2026 literature checks) |
|---|---|---:|---:|---|---|
| 1 | Cap sets $\mathbb{F}_3^{10}$ ($>2432$) | 12% | **3–5%** | **Too high** | Two of the three planned attacks are dead ends: doubling Holden's $1104$ stalls at $1184/2368$ (`RESULTS.md`), and we proved exhaustively that every $6$-flat of FunSearch's $512$-cap $B_+$ has size $\le 96$, so $R_2(B_+,g) \le 4(512+96)=2432$ for *all* reflections $g$ (`CAPSET_IDEAS.md`). $2432$ has stood since Edel (2004) and survived FunSearch, AlphaEvolve, and Holden+GPT-6 Astra (Nov 2026). Only genuinely new orbit/product searches (see `CAPSET_IDEAS.md`) keep odds at ~3–5%. |
| 2 | Cap sets $\mathbb{F}_3^{11}, \mathbb{F}_3^{12}$ ($>5744, >12928$) | 6% | **2–3%** ($\mathbb{F}_3^{11}$), **6–8%** ($\mathbb{F}_3^{12}$) | **Split: high for 11, fair/low for 12** | $\mathbb{F}_3^{11}$ was *just* raised $+240$ to $5744$ by Holden (arXiv:2611.19543, Nov 2026), and $R_2$ from $\mathbb{F}_3^7$ is far short ($632$ vs $719$). By contrast, **$\mathbb{F}_3^{12}$ ($12928=2\cdot 6464$)** has more slack: Edel's $6464 = 56\cdot 112 + 16\cdot 12$ only places $16$ of $56$ possible $E_6$ points in $\mathrm{PG}(5,3)$, and Holden's $\Phi(K_{236}) = 12928$ ties it exactly. Also misses $\mathrm{PG}(8,3)>541$ (smaller space, still open since Holden's $1104$ is not centrally symmetric!). |
| 3 | Cap set capacity constant (Tao 4a) | 8% | **1–2%** | **Way too high** | Crowded and moving weekly: Lu (arXiv:2611.30110, Nov 23, 2026) hit `2.229206` via 14-step closed-walk synchronization + $2\times 2$ transfer matrices + 7D cross-layer filling, already superseded by `2.2296` (PR #525, Dec 3, 2026). The easy admissible-set regime (FunSearch / X-evolve arXiv:2508.07932 `2.2203`) is obsolete; chasing 4th-decimal increments on 2 cores risks getting scooped for minimal profile. |
| 4 | Cap sets $\mathbb{F}_3^7, \mathbb{F}_3^8$ ($>236, >512$) | 2% | **<0.5%** ($n=7$), **0.5–1%** ($n=8$) | **Slightly too high** | $236$ has survived 32 years (Calderbank–Fishburn 1994) and extensive SAT/ILP/LLM attacks; $512$ is a strong basin (`RESULTS.md` $R_2$ ILS repeatedly hits $512$ and never $520$). |
| 5 | Small Ramsey $R(5,k), R(6,k)$ cells | 10% | **25–35%** (for *some* DS1 cell; ~3–5% for $R(5,6)$) | **Too low** | **Under-rated!** Just in Oct 2026, Fritz Cremer (arXiv:2610.12122) improved $R(6,8)\ge 135$ and $R(8,10)\ge 345$ with plain local search + independent clique checkers. Dozens of open cells in Radziszowski DS1 (e.g. $R(5,8), R(5,9), R(6,7), R(6,9), R(7,7), R(7,8)$, plus 3-color $R(3,4,k), R(4,4,k)$) have cyclic/block-circulant records on $80$–$350$ vertices where C tabu/SA/ILS runs millions of evaluations/sec on 2 cores in $<5$ MB RAM. |
| 6 | $R(5,5) \ge 44$ | <0.5% | **<0.01%** | **About right (effectively 0%)** | Angeltveit–McKay (arXiv:2409.15709, updated 2025) gave $R(5,5)\le 46$; all 656 known $(5,5,42)$-graphs fail to extend; overwhelming evidence $R(5,5)=43$. Skip. |
| 7 | $R(3,3,3,3) \ge 52$ | 1% | **0.5–1%** | **About right** | Chung's 51-coloring (1973) has stood for 53 years; upper bound just fell to $\le 61$ / $\le 60$ (Tatarevic arXiv:2610.36648, Oct 2026). Unlikely to exist or fall on 2 cores. |
| 8 | Schur $S(6)$, weak Schur $WS(6)$ | 8% | **1–2%** ($S(6)\ge 539$), **5–8%** ($WS(6)$) | **Too high for $S(6)$** | $S(6)$ just jumped twice in Oct–Nov 2026 ($536\to 537$ Chen–Zhu–Long arXiv:2610.31362; $\to 538$ Zenodo Nov 2026), and Bengone et al. (arXiv:2607.15034) already harvested shifted S-template recurrences $S(k+2)\ge 10S(k)+2$. $S(6)$ is actively saturated by cluster SAT/AI searches. By contrast, **weak Schur $WS(6)$** is much less crowded. |
| 9 | van der Waerden lower bounds | 20% | **20–30%** | **About right** | Two major 2026 papers: Campos–Fox–Schildkraut (arXiv:2608.20824) proved Erdős's asymptotic $w(k)\ge (1-o(1))k2^{k-1}$, and Seonbin Kim (arXiv:2610.32000, Oct 2026) just swept cubic–sextic power-residue blocks for multicolour $W(r,k)$. Easy power-residue cells were just harvested, though mixed/cyclic cells ($W(3,k), W_c(k,r)$, cf. Liber arXiv:2509.07926) remain accessible; profile per cell is indeed low unless hitting a headline 2-color cell like $W(2,7)$. |
| 10 | Kissing numbers $d=12..24$ | 3% | **<0.5%** | **Too high** | Completely strip-mined in 2026: Qiushi Engine (arXiv:2609.35051, Sept 2026) autonomously moved **19 dimensions**, alongside PackingStar and EinsteinArena ($K(11)\ge 604$). Two CPU cores cannot compete with GPU/multi-agent swarms here. |
| 11 | Hadwiger–Nelson: 5-chromatic UDG ($<509$ vertices) | 3% | **8–15%** | **Too low!** | **Biggest sleeper on the shortlist.** Parts's 509-vertex record (arXiv:2010.12665, **2020**) was found on a 2020 desktop using SAT pruning and has NOT been beaten in 6 years — not because it is tight, but because Polymath16 went quiet and LLM/GPU swarms have largely ignored it (no smooth continuous objective). The only 2026 arXiv result is Haugland (arXiv:2608.04542), a *Moser-spindle-free* 2131-vertex graph. Modern CaDiCaL 1.9.5 (already installed via `pysat`!) + algebraic coordinate pools ($\mathbb{Z}[\omega, \frac{1+\sqrt{-11}}{2}, \dots]$) + SAT-guided local vertex replacement / sub-spindle merging fits 2 cores and $<2$ GB RAM ideally, with DRAT proof verification and very high profile. |
| 12 | Hadamard conjecture: open orders $>2000$ | 2% | **<0.5%** | **Too high** | Egan–Kotsireas–London–Ó Catháin (arXiv:2610.27175, Oct 2026) confirms all orders $<2000$ (including 668) were settled in mid-2026. The ~79 remaining open orders $\le 10000$ require Goethals–Seidel / Turyn searches of size $2^{44}$–$2^{50}$ with cluster PSD filtering — totally unsuited to 2 cores / 2 GB. |
| 13 | Heilbronn triangle problem (small $n$) | 8% | **1–2%** ($n\le 12$), **4–6%** ($n\in [13,20]$) | **Too high** | Sudermann-Merx just **certified global optimality** for $n\le 9$ in the unit square (arXiv:2603.11107, 2026) and $n\le 8$ in the unit triangle (arXiv:2607.15021, 2026), and AlphaEvolve / leapsinbounds (Nov 30, 2026) heavily optimized small $n>9$. Continuous non-convex minimax on 2 cores is outgunned. |

---

## 2. Already Solved / Materially Shifted in 2026 (Verify Before Working)

- **Heilbronn $n \le 9$ (unit square) & $n \le 8$ (unit triangle)**: **Certified globally optimal** in 2026 (Sudermann-Merx, arXiv:2603.11107, arXiv:2607.15021). Do not waste cycles on $n\le 9$.
- **Hadamard orders $< 2000$ (including 668)**: All resolved by Aug 2026 (surveyed in Egan et al. arXiv:2610.27175).
- **2-color asymptotic van der Waerden**: Erdős conjecture $w(k)\ge (1-o(1))k2^{k-1}$ proved by Campos–Fox–Schildkraut (arXiv:2608.20824), and cubic–sextic power-residue blocks for $W(r,k)$ swept by Kim (arXiv:2610.32000).
- **Kissing numbers**: 19 dimensions just updated by Qiushi Engine (arXiv:2609.35051) + PackingStar + EinsteinArena.
- **Ramsey $R(6,8)$ and $R(8,10)$**: Just bumped to $\ge 135$ and $\ge 345$ by Cremer (arXiv:2610.12122, Oct 2026) — verify exact current DS1 / leapsinbounds cell before targeting any Ramsey cell.
- **Projective cap $\mathrm{PG}(7,3)$**: The 2012 survey value $248$ is already surpassed by **$256$** (the projective quotient $B_+/\{\pm 1\}$ of FunSearch's $512$-cap $B_+ = R_2(H)$).

---

## 3. High-Profile, 2-Core-Friendly Missing Candidates

These concrete, checkable problems fit a 2-core / <2 GB box far better than #3, #10, #12, #13 and are NOT yet strip-mined by GPU/LLM swarms:

1. **$(k, g)$-Cages (Smallest $k$-regular graph of girth $g$ — Exoo–Jajcay Dynamic Survey DS16):**
   - *Concrete targets:* Open upper-bound records on $40$–$250$ vertices, e.g., $(3,13)$-cage, $(4,7)$-cage, $(5,7)$-cage, $(6,7)$-cage, $(7,5)$-cage, $(8,5)$-cage (exact current record table in Exoo–Jajcay DS16, *Electronic J. Combinatorics*).
   - *Why 2-core friendly:* Voltage-graph / Cayley / $m$-lift / excision + SAT/tabu search over small quotient graphs ($10$–$40$ base vertices) runs in MBs of RAM; exact certificate is an adjacency list verified in $<1$ ms (degree + BFS girth). High profile in algebraic graph theory and completely un-swarmed by AlphaEvolve/Qiushi.
   - *Estimated 2-week odds:* **20–30%** for at least one record cage reduction.

2. **Projective Ternary Caps $\mathrm{PG}(8,3) > 541$ and $\mathrm{PG}(10,3) > 2744$ (and Quaternary Quantum Caps in $\mathrm{PG}(m,4)$):**
   - *Concrete targets:* $\mathrm{PG}(8,3)$ record is still **$541$** (Bierbrauer–Edel computer search; Holden's $1104$-cap in $\mathbb{F}_3^9$ is *not* centrally symmetric so it does not quotient to $552$!). Space has only $9841$ points (one-third the size of $\mathrm{PG}(9,3)$!), so Kramer–Mesner orbit searches ($C_{13}$ has $757$ orbits; parity-code / $S_4$ / $A_5$ / block-diagonal groups have $50$–$300$ orbits) are dramatically faster than in $\mathrm{PG}(9,3)$. Note: any $\mathrm{PG}(8,3)$ cap of size $\ge 553$ also immediately beats Holden's $1104$ in $\mathbb{F}_3^9$!
   - Also **Grassl's Code Tables (`codetables.de`)** for ternary linear codes $[n,k,d]_3$ (a projective $n$-cap in $\mathrm{PG}(k-1,3)$ is literally an $[n, n-k, 4]_3$ dual code!) and quaternary additive / quantum stabilizer codes $[[n, k, d]]$ (Bierbrauer–Edel survey Section 11).
   - *Estimated 2-week odds:* **10–15%** for $\mathrm{PG}(8,3) > 541$ or a Grassl code/quantum-cap table improvement.

3. **Small Graph Turán / Zarankiewicz Numbers $\mathrm{ex}(n, C_4)$, $\mathrm{ex}(n, K_{2,3})$, $\mathrm{ex}(n, K_{3,3})$, $\mathrm{ex}(n, C_6)$ (and Edge/Vertex Folkman Numbers):**
   - *Concrete targets:* Exact tables for $\mathrm{ex}(n, C_4)$ ($n \ge 33$), $\mathrm{ex}(n, K_{3,3})$ ($n \in [25, 60]$), and **bipartite Zarankiewicz $z(m, n; 2, 2)$ / $z(m, n; 3, 3)$** (standard benchmark tables in extremal graph theory, e.g., Damásdi–Héger–Szőnyi / Radziszowski / OEIS A006855).
   - *Why 2-core friendly:* Incident graphs / polarity graphs / cyclic-coset / C local search with incremental $C_4$-count updates run at millions of flips/sec on 2 cores; exact verification takes milliseconds.
   - *Estimated 2-week odds:* **20–30%** for a table cell improvement (moderate-to-high profile for $K_{3,3}$ or $C_4$ near polarity-graph gaps).

4. **3-AP-Free Subsets of $[N]$ ($r_3(N)$, OEIS A003002) & Moser's Cube Problem ($c_d$, Polymath1):**
   - *Concrete targets:* $r_3(N)$ for $N \in [130, 500]$ (exact only up to $N \approx 123$, Gasarch–Wroblewski tables) and Moser's cube $c_7, c_8$ (avoiding combinatorial lines in $\{0,1,2\}^d$; exact same SAT/orbit-ILS tooling as cap sets, far less explored since Polymath1!).
   - *Estimated 2-week odds:* **15–25%** for $r_3(N)$ cells or $c_7/c_8$ lower bounds.

---

## 4. Top-3 Ranking for a 2-Core Box (Combining Profile $\times$ Odds $\times$ 2-Core Fit)

1. **Rank #1: Small Ramsey Cells — #5 ($R(5,k)$ for $k \ge 8$, $R(6,k)$ for $k \ge 7$, $R(7,k)$, and 3-color $R(3,4,k), R(4,4,k)$)**
   - *Why #1:* Highest **Profile $\times$ Probability** product (**25–35%** odds in 2 weeks of a verified, citable Radziszowski DS1 table record, just proven feasible by Cremer's Oct 2026 local-search paper arXiv:2610.12122). Pure C block-circulant / Cayley / tabu-SA search saturates 2 cores with $<10$ MB RAM and produces tiny, rock-solid adjacency-matrix certificates verified by two independent clique checkers.
   - *(Strong runner-up in the same combinatorial-graph slot: **$(k,g)$-Cages** from Exoo–Jajcay DS16, 20–30% odds, zero LLM-swarm competition.)*

2. **Rank #2: Hadwiger–Nelson — #11 (Smaller 5-Chromatic Unit-Distance Graph, $< 509$ Vertices)**
   - *Why #2:* **Highest prestige per CPU-hour.** A `<509`-vertex 5-chromatic UDG with a DRAT unsatisfiability certificate would immediately be front-page discrete geometry news (the 509 record has stood since 2020 and is *not* being swarmed by GPU/LLM agents). Modern `CaDiCaL` (already installed in `pysat`) + SAT-guided pruning/replacement on expanded algebraic coordinate rings is tailor-made for a 2-core, 2 GB box (**8–15%** odds in 2 weeks; also Moser-spindle-free `<2131` is a quick high-odds secondary target!).

3. **Rank #3: Cap Sets — #1/#2 Pivoted to New Orbit/Product Machinery ($\mathrm{PG}(8,3)>541$, $\mathrm{PG}(9,3)>1216$ / $\mathbb{F}_3^{10}>2432$, $\mathrm{PG}(11,3)>6464$ / $\mathbb{F}_3^{12}>12928$)**
   - *Why #3:* Iconic prestige and existing exact checker infrastructure in `capset/`, **provided** you abandon the exhausted routes (Holden-1104 doubling, $R_2(B_+)$, rainbow carriers) and pivot to the concrete unexplored constructions in `CAPSET_IDEAS.md` (specifically: projective $PR_2$ on $E_{32}/\pm$ in $\mathrm{PG}(5,3)$, parity-code Kramer–Mesner groups, targeted-deletion $L_4^*$ on Edel's seed, $\mathrm{PG}(8,3)>541$, and $\mathrm{PG}(11,3)>6464$). Realistic odds on $\mathbb{F}_3^{10}$ alone are **3–5%**, rising to **10–15%** across the ternary cap family $\{\mathrm{PG}(8,3), \mathrm{PG}(9,3), \mathbb{F}_3^{10}, \mathrm{PG}(11,3), \mathbb{F}_3^{12}\}$. Time-box it to 3–5 days; if the new orbit families plateau, pivot directly to #1 (Ramsey DS1) and #2 (Hadwiger–Nelson `<509`).
