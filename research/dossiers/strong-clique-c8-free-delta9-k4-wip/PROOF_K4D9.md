Neon brainstorm/plan, not a proof; native review pending

# PROOF_K4D9 — Brainstorm, Proof Plan & Feasibility for $k = 4, \Delta = 9$ ($C_8$-free strong clique $|C| \le 7(\Delta - 3) = 42$)

> **Scope & epistemic status:** Planning and feasibility analysis based on `STRC6/k4d10` (read-only), `STRC6/k4d11` §0 (read-only), and bounded computational experiments in `/tmp/k4d9/`. Nothing here is a formal proof or Lean theorem.

---

## (0) Sanity of the target: is $|C| \le 42$ the truth at $\Delta = 9$?

**Result of sanity search: no counterexample ($|C| \ge 43$) was found; the best verified construction achieves $|C| = 42$ (hairy $K_7$).** The target $7(\Delta - 3) = 42$ remains plausible and consistent with all known extremal families.

### Extremal and structured candidates tested at $\Delta = 9$

| Family / Construction | Formula in $\Delta$ | Best $|C|$ at $\Delta = 9$ | Notes (verified in `/tmp/k4d9/sanity*.py`) |
|---|---|---:|---|
| **Hairy $K_7$** ($K_7 + 3$ pendants per vertex) | $7(\Delta - 3)$ | **42** | $n=28, m=42$, $C_8$-free, $2K_2$-free, $\Delta=9$. Sharp lower bound. |
| **$G_4^{(2)}$** ($K_4 \vee I_2 + K_{2,\Delta-4} +$ pendants on $K_4$) | $6\Delta - 14$ | **40** | $n=27, m=40$, $C_8$-free, $2K_2$-free, $\Delta=9$. (First beats $7(\Delta-3)$ at $\Delta = 6$: $22 > 21$.) |
| Hairy $K_6$ ($K_6 + 4$ pendants per vertex) | $6\Delta - 15$ | 39 | $n=30, m=39$, $C_8$-free, $2K_2$-free. |
| **$G_4^{(3)}$** ($K_2 \vee I_3 + K_{3,\Delta-2} +$ pendants on $K_2$) | $5\Delta - 7$ | **38** | $n=22, m=38$, $C_8$-free, $2K_2$-free. (First beats $7(\Delta-3)$ at $\Delta = 6$: $23 > 21$.) |
| Exhaustive indep.-set blow-ups of all 98 conn. $2K_2$-free graphs ($3 \le n \le 6$) | — | 38 | Attained uniquely by $G_4^{(3)}$ (`K_3` + pendants, parts `[5,5,7,3,1,1]`). |
| Exhaustive indep.-set blow-ups of all 341 conn. $2K_2$-free graphs ($n = 7$) | — | 38 | Attained by twin-split $G_4^{(3)}$ (parts `[3,1,5,6,1,5,1]`; 263 s exhaustive). |
| Exhaustive clique-part blow-ups of conn. $2K_2$-free graphs ($n \le 5$) | — | 31 | Max over edge-dominating clique parts. |
| Clique gluings $K_a \cap_s K_b$ + shared pendants ($3 \le b \le a \le 7$) | — | 35 | $K_6 \cap_5 K_6$ + shared hairs ($n=22, m=35$). ($K_7 \cap_s K_b$ creates $C_8$ for $s \ge 2$ or loses strongness across sides.) |
| $K_7 - e$ + $s \ge 1$ shared leaves | — | $C_8$ | Fails immediately ($s=1$ already closes $C_8$ via HC7-3). |
| Bipartite chain graphs ($2K_2$-free bipartite, any $n$) | $\le 3\Delta + 6$ | 33 | Avoiding $(4,4,3,2)$ degree prefix caps $\sum d_i \le \max(9+24, 18+14, 27+6) = 33$. |
| Bipartite $K_{a,b}$ + dual-chain extensions ($a+b \le 7$) | — | 33 | Best $(a,b)=(1,3)$, $d_A=(6), d_B=(8,8,8)$ ($K_{3,9}$ + 6 pendants at the single $U_A$ vertex). |
| Complete bipartite $K_{3,b}$ ($b \le 9$) | $3\Delta$ | 27 | $K_{3,9}$ ($n=12, m=27$). |
| $C_5$ independent-set blow-ups / $C_5$ clique blow-ups | — | 28 / 12 | Best $C_5$ indep. blow-up: parts `(1,1,1,2,8)` ($m=28$); clique blow-up: `(1,1,1,1,3)` ($m=12$). |
| Complete tripartite $K_{a,b,c}$ | — | 23 | Best `(1,2,7)`. |
| Hairy $(K_a \vee I_b)$ ($1 \le a \le 6$) | $a\Delta - \binom{a}{2}$ | 39 | Any split graph $K_a + I_b$ has $\le a\Delta - \binom{a}{2} \le 42$ for $a \le 7$. |

Notably, the three natural linear families $7\Delta - 21$, $6\Delta - 14$, and $5\Delta - 7$ all meet at $\Delta = 7$ ($= 28$) and cross over at $\Delta = 6$ ($21 < 22 < 23$). At $\Delta = 9$ there is still a 2-edge gap between hairy $K_7$ ($42$) and $G_4^{(2)}$ ($40$), vs. a 3-edge gap at $\Delta = 10$ ($49$ vs. $46$).

### Small-$n$ exact bounds, local search, and bounded SAT/MaxSAT

- **Exact $\mathrm{ex}(n, C_8; \Delta \le 9)$ via `genc8 -D9`** (`/tmp/k4d9/sanity_extra.py`):
  - $n=8: 22$ (1 graph), $n=9: 24$ (1), $n=10: 27$ (1), $n=11: 30$ (2), $n=12: 34$ (3), $n=13: 39$ (2).
  - Hence **no graph on $\le 13$ vertices** can reach $|C| = 43$ (even $|E(G)| \le 39$).
- **Simulated annealing** (`/tmp/k4d9/sanity_search.py`): 13 runs ($N \in \{16,20,24,28,30,32,35,36\}$, 40k–50k iters each, initialized from `random`, `hairy7`, `hairy6`, `k39`, `k4_3k1`, `c5blow`): random starts peaked at $|C| = 36$, `hairy7` starts stayed at $42$, never reaching $43$.
- **Ruin-and-recreate LNS** (`/tmp/k4d9/sanity_part2b.py`): 6 runs (800 ruin-and-recreate rounds each, $N \in \{20,24,28,30,32\}$, initialized from `g4_2`, `hairy7`, `random`): random starts peaked at $38$, `g4_2` stayed at $40$, `hairy7` stayed at $42$.
- **Exact CEGAR-MaxSAT & symmetry-broken CEGAR-SAT** (`/tmp/k4d9/sanity_sat.py`, PySAT `RC2` / `CaDiCaL195`):
  - Exact CEGAR-MaxSAT on $N = 8$ ($\Delta \le 9$) returned $\max |C| = 22$ (0.02 s, positive control).
  - Symmetry-broken CEGAR-SAT on $(7,0)$ barrier $G[U] = K_6 + K_1$ with $|W| = 9$, target $|C| \ge 43$: `UNSAT` in 26 rounds / 1,300 $C_8$-cuts (0.45 s). Tighter barriers (`K5+2K1`, `K4+3K1`, `K4+K2+K1`, `K3+K3+K1`, $|W|=9$) hit the 150-round cut budget without finding a $C_8$-free model (consistent with no counterexample; these are analyzed structurally in Sections (1)–(2)).

**Conclusion for (0):** Target $|C| \le 42$ passes sanity; proceed to the cell analysis.

---

## (1) The $(|U|, T)$ cell table at $\Delta = 9$ ($\text{need} = 43$)

### Framework & reusable $\Delta$-free / $\Delta = 9$ machinery

The Tutte–Berge framework from `STRC6/k4d11` §0 and `STRC6/k4d10` transfers verbatim:
- $H = (V, C)$ has $\nu(H) \le 7$ ($\Delta$-free), giving a barrier $U$ with $T = \sum \lfloor |Q_i|/2 \rfloor$ and $|U| + T \le 7$.
- $|C| \le C_{\text{in}} + \sum_{x \in U} n_x + e(H - U)$, with $C_{\text{in}} \le e(G[U]) = \binom{|U|}{2} - |F|$ and $n_x \le \operatorname{cap}_x := \min(9,\, 9 - (|U| - 1) + d_F(x))$.
- Violation means $|C| \ge 43$, i.e. $\sum_{x \in U} n_x \ge 43 - e(G[U]) - e(H - U)$, and naively $9|U| - e(G[U]) + e(H - U) \ge 43$.

**$\Delta = 10$ closures that carry over verbatim:**
1. **Lemma K7C (`K4D10M.K7.k7c`)**: requires only $\Delta \ge 6$ (`CRITIQUE` E43), so **verbatim at $\Delta = 9$**. Any 7-set spanning $\ge 18$ $C$-edges gives $|C| \le 7(9 - 3) = 42$. Every exterior component can therefore be assumed **dense-free** (no 7-set with $\ge 18$ $C$-edges).
2. **Sharp Lemma (SL), Weight-8 Cycle Lemma, `extU` (triple pigeonhole + detour cycles), Lemmas K4P & K4P′**: all $\Delta$-free (parametrized by $\operatorname{cap}_x$).
3. **Lemma Q (`K4D10M.LQ.lemmaQ`)**: $\Delta$-free (5-vertex $Q \supseteq K_5 - 2$ + 2-path $x{-}y{-}z$ in $G[U]$ with $n_x, n_z \ge 3$ gives $C_8$). However, the $(5,2)$ cell arithmetic around Lemma Q does **not** close verbatim (`bad = 26` at $\Delta = 9$ vs. `0` at $\Delta = 10$; fixed by two new 5-line hand lemmas Q3 and Q3′ below).
4. **Lemma QH & `genU` rules R1–R5**: structurally $\Delta$-free (replace degree cap $10 \to 9$ in R4/R5 and in $6a + 2e \le 78$ for $(3,4)$).
5. **Lemma `HamCert` (`K4D10Y.Q8` / `H8`)**: $\Delta$-free! Proves every 8-vertex dense-free $C_8$-free graph has $\le 19$ edges ($U(8) = 19$).
6. **Small-cell / plain SDR closures**: $(5,0)$, $(5,1)$, and $(6,0)$ still close with `bad = 0` under the plain weight-8/SDR abstraction (`w5`, `w6d`).

**Two new $\Delta$-free structural lemmas discovered for $\Delta = 9$ (dramatically simplifying exterior cells):**
- **Lemma `SCCyc(9..15)` (Strong-Clique Circumference $\le 7$):** No $C_8$-free graph contains a cycle $C_L$ ($L \in \{9, \dots, 15\}$) whose edges all lie in a strong clique $C$. (For $L \ge 16$, $C_L$ contains an 8-matching, contradicting $\nu(H) \le 7$.) Verified in `/tmp/k4d9/measure_ext.py`: a ChordSound-style branching certificate closes **all 7 lengths $L = 9..15$ in just 15 total leaves and 379 $C_8$-forbids** ($L=9$: 5 leaves; $10,11,12,14$: 2 leaves each; $13,15$: 1 leaf each via pure unit propagation!). Replacing `CH(9..13)` (116 modules) with `SCCyc(9..15)` + Dirac proves $\operatorname{circumference}(H) \le 7$ for **all** $n$, giving the dense-free ladder:
  - Without `HamCert` / $\Delta \le 9$: $U_c(8..15) = 20, 23, 26, 30, 33, 36, 39, 42$.
  - With `HamCert` ($U(8) = 19$) and $\Delta \le 9$ (excluding $K_6 \cdot K_6$ of cut-degree 10, so $U(11) \le 29$):
    $$U_{c,9}(1..15) = 0, 1, 3, 6, 10, 15, 17, 19, 22, 25, 29, 32, 35, 38, 41.$$
- **Lemma `SC-cut` (Cross 2-Matching Across Disjoint / Cut Splits):** If $A', B' \subseteq V(H)$ are vertex-disjoint with vertex-cover numbers $\tau(C[A']) \ge 2$ and $\tau(C[B']) \ge 2$, then by Kőnig's theorem on the bipartite cross-$G$-edge graph between non-isolated vertices of $A'$ and $B'$, strong-cliqueness forces two vertex-disjoint cross $G$-edges $a_1 b_1, a_2 b_2$. Whenever every pair $(a_1, a_2)$ in $A'$ and $(b_1, b_2)$ in $B'$ admit $C$-paths of lengths $j_A + j_B = 8$ (e.g., $P_4 + P_4$ or $P_5 + P_3$), $G$ contains a $C_8$. (In particular, disjoint $K_5 + K_3$, $(K_7-4) + (K_7-4)$, $K_6 \cdot K_6 - e$, and all `7+7`/`8+6` cut-splits at $\Delta \le 9$ are impossible without even touching $U$.)

### Full $(|U|, T)$ cell table at $\Delta = 9$ (36 cells with $|U| + T \le 7$)

Values below are from `/tmp/k4d9/cell_analysis.py` and `/tmp/k4d9/measure_geng.py`:
- $h_{\text{true}}(t) = \mathrm{ex}(2t+1, C_8) = [0, 3, 10, 21, 24, 31, 42, 45]$ (Afzaly–McKay).
- $h_{\Delta 9}(t) = \mathrm{ex}(2t+1, C_8; \Delta \le 9) = [0, 3, 10, 21, 24, 30, 39, \le 45]$ (`genc8 -D9`).
- $h_{\text{lad}}(t) = U_{c,9}(2t+1) = [0, 3, 10, 17, 22, 29, 35, 41]$ (`K7C` + `HamCert` + `SCCyc(9..15)` + $\Delta \le 9$).

| Cell $(|U|,T)$ | $9|U| + h_{\text{true}}$ (part.) | $9|U| + h_{\text{lad}}$ (part.) | Min $e(H-U)$ if $e_U=0$ | Status at $\Delta = 9$ (vs. $\Delta = 10$) |
|---|---:|---:|---:|---|
| $(0,0)..(0,6)$ | $0..42$ | $0..35$ | $43$ | **NAIVE-OK** (7 cells; $(0,6)$ tight at $42$, or $35$ via ladder) |
| $(1,0)..(1,5)$ | $9..40$ | $9..38$ | $34$ | **NAIVE-OK** (6 cells) |
| $(2,0)..(2,4)$ | $18..42$ | $18..40$ | $25$ | **NAIVE-OK** (5 cells; $(2,4)$ tight at $42$, or $40$ via ladder) |
| $(3,0)..(3,2)$ | $27..37$ | $27..37$ | $16$ | **NAIVE-OK** (3 cells) |
| $(4,0), (4,1)$ | $36, 39$ | $36, 39$ | $7$ | **NAIVE-OK** (2 cells) |
| **$(0,7)$** | $45$ `[7]` | **$41$ `[7]`** | $43$ | **CLOSED by `SCCyc(9..15)` + Ladder** (was `CH(9..13)` at $\Delta=10$; **easier** with `SCCyc`!) |
| **$(1,6)$** | $51$ `[6]`/`[3,3]` | $44$ `[6]` | $34$ | **OPEN — NEWLY HARD** (closed by `cor13_edges` at $\Delta=10$) |
| **$(2,5)$** | $49$ `[5]`/`[3,2]` | $47$ `[5]` | $25$ | **OPEN — MUCH HARDER** (was unique $K_6 \cdot K_6$ at $\Delta=10$) |
| **$(3,3)$** | $48$ `[3]` | $44$ `[3]` | $16$ | **OPEN — NEWLY NON-TRIVIAL** (was pure K7C at $\Delta=10$) |
| **$(3,4)$** | $51$ `[4]` | $49$ `[4]` | $16$ | **OPEN — MUCH HARDER** ($e \ge 16$ vs. $e \ge 20$ at $\Delta=10$) |
| **$(4,2)$** | $46$ `[2]` | $46$ `[2]` | $7$ | **OPEN — SLIGHTLY HARDER** (was 2-line hand at $\Delta=10$; now 2 `gen43` vectors) |
| **$(4,3)$** | $57$ `[3]` | $53$ `[3]` | $7$ | **OPEN — DRASTICALLY HARDER** ($e \in 10..17$ vs. $13..17$; 39× raw vectors) |
| **$(5,0)$** | $45$ `[]` | $45$ `[]` | $-2$ | **CLOSED verbatim by `w5` (`bad = 0`)** |
| **$(5,1)$** | $48$ `[1]` | $48$ `[1]` | $-2$ | **CLOSED verbatim by `w5` (`bad = 0`)** |
| **$(5,2)$** | $55$ `[2]` | $55$ `[2]` | $-2$ | **OPEN — HARDER** (Lemma Q needs Q3/Q3′; `e=5..7` 18× more `w5` vectors) |
| **$(6,0)$** | $54$ `[]` | $54$ `[]` | $-11$ | **CLOSED verbatim by `w6d` (`bad = 0`)** |
| **$(6,1)$** | $57$ `[1]` | $57$ `[1]` | $-11$ | **OPEN — HARDER** (127 `w6d` vecs vs. 2; 26 after K4P → `genU(6)`) |
| **$(7,0)$** | $63$ `[]` | $63$ `[]` | $-20$ | **OPEN — MUCH HARDER** (791 `w70d` vecs vs. 13; 114 orbits post-K4P need new closure) |

**Key structural observation:** **Zero new cells open up at $\Delta = 9$**—all 23 naive-OK cells stay $\le 42$ (even using only the Lean ladder), and the exact same 13 cells exceed 42 as at $\Delta = 10$. However, dropping $\Delta$ from $10$ to $9$ lowers every vertex cap by $1$ while lowering the target by $7$, shifting exterior edge thresholds down by $7 - |U|$ (a shift of 3 edges at $|U|=4$, 4 edges at $|U|=3$, 5 edges at $|U|=2$, 6 edges at $|U|=1$, 7 edges at $|U|=0$).

---

### Cell-by-cell breakdown of the 13 open cells (closing ideas & exact enumerations)

1. **$(0, 7)$ — `need = 43` (14–15v components; all other partitions $\le 41$):**
   - **Closing idea:** `SCCyc(9..15)` (15-leaf certificate) + Dirac gives $\operatorname{circumference}(H) \le 7$; dense-free ladder gives $U_c(15) = 42 < 43$ (even without $\Delta \le 9$ or `HamCert`; with them, $U_{c,9}(15) = 41$). No `ex(14, C8)` or `ex(15, C8)` enumeration needed!
   - **Enumeration needed:** 7 tiny `SCCyc(L)` trees ($L = 9..15$, 15 leaves total) + `K4D10M.Ladder` extended to $n = 15$ via Dirac.

2. **$(1, 6)$ — `need e(H-U) >= 34` (since $n_0 \le 9$):**
   - **Partitions reaching $\ge 34$ (dense-free, $\Delta \le 9$):**
     - `[5,1]` ($\le 29+3=32$), `[4,2]` ($\le 22+10=32$), `[3,2,1]` ($\le 30$), `[2,2,2]` ($\le 30$), and 12v `[6]` ($U_{c,9}(12) = 32 < 34$): **closed by ladder**.
     - `[3,3]`: $17 + 17 = 34$, i.e. two $(K_7 - 4)$ components (55 unordered pairs). **55/55 killed by `SC-cut`** (cross 2-matching + $P_4+P_4$).
     - `[6]` (13v, $34 \le e \le 35$): by `SCCyc` + Dirac, either a cut-vertex split `7+7` ($17+17=34$, $\deg(s) \le 9$: **1,081/1,081 killed by `SC-cut`**) or `8+6` ($19+15=34$, $\deg(s) \le 9$: **7/7 killed by `SC-cut`**), or a degree-$\le 3$ vertex deleting down to a 12v strong-clique subgraph with $e \ge 31$ (`genc8d7 -D9 12 31:32`: 13 graphs at $e=32$, 78 at $e=31$, **91/91 killed by `SC-cut`**).
   - **Closing idea:** Prove inductively $U_{\text{sc}}(11) \le 26$ (no 11v dense-free $C_8$-free strong clique with $\Delta \le 9$ has $e \ge 27$, verified: all $1+5+43 = 49$ such graphs fail `SC-cut`) + `SC-cut` on `7+6` (12v) and `7+7`, `8+6` (13v) $\implies U_{\text{sc}}(12) \le 30 \implies U_{\text{sc}}(13) \le 33 < 34$.
   - **Enumeration needed:** Zero 13v or 12v graph search if $U_{\text{sc}}(11) \le 26$ is certified inductively (shared with $(2,5)$ below).

3. **$(2, 5)$ — `need e(H-U) >= 25` ($e \le 29$ after K7C + $\Delta \le 9$):**
   - **Partitions reaching $\ge 25$:**
     - `[3,1,1]` ($\le 23$), `[2,2,1]` ($\le 23$): closed by ladder.
     - `[4,1]` (9v + 3v): forced $22 + 3 = 25$, **unique graph** $(K_3 \vee (I_6 + e)) + K_3$, killed by both `SC-cut` and `QH`.
     - `[3,2]` (7v+5v or 6v+5v, $25 \le e \le 27$): **123 pairs** total; 119/123 killed directly by `SC-cut`, and the other 4 are $(K_6 \text{ or } K_6-e) + \text{pendant}$ paired with $K_5(-e)$, so **123/123 killed by `SC-cut` on the 2-core**.
     - `[5]` 10v ($e = 25$, since $U_{c,9}(10) = 25$): **2 graphs** (1 `SC-cut`, 1 `QH` $\implies$ **0 survivors**).
     - `[5]` 11v ($25 \le e \le 29$): **882 graphs** (`e=29: 1`, `28: 5`, `27: 43`, `26: 190`, `25: 643`). `SC-cut` kills **780** (including 49/49 for $e \ge 27$!), `QH` kills **99**, leaving **only 3 survivors** (all at $e = 25$, degree sequences `[9,9,8,3^8]`, `[9,9,9,3^7,2]`, `[9,9,9,4,3^6,1]`, all 3-hub `Hub′` graphs with total hub spare $\le 1$ — killed in one line by `Hub′`).
   - **Closing idea & enumeration needed:** Closing the 3 survivors is trivial (`Hub′`), and `SC-cut`/`QH` handle the rest, **but proving list-completeness of 11v ($e \ge 25$) without `geng`** requires an inductive decomposition via `SCCyc` (cut-splits `6+6, 7+5, 8+4, 9+3, 10+2` + degree-$\le 3$ deletion down to 10v $e \ge 22$: **343 connected graphs** = `2 + 8 + 67 + 266`, deleting down to 9v $e \ge 19$: 395 graphs).

4. **$(3, 3)$ — `need e(H-U) >= 16` ($e \in \{16, 17\}$ after K7C):**
   - **Open `wud` vectors:** `e=16`: 1 vector ($F = K_3, m = (9,9,9)$); `e=17`: 4 vectors (2 $F$-classes).
   - **Components:** Only connected 7v graphs (`10` at $e=17$, `21` at $e=16$; 6v max is 15, `{5,3}` max is 13).
   - **Closing idea:** `QH` closes **30/31** graphs (10/10 at $e=17$, 20/21 at $e=16$); the sole survivor (`K_6 + pendant`, degs `[1,5^5,6]`) closes via `genU(NU=3)` in **721 nodes**.

5. **$(3, 4)$ — `need e(H-U) >= 16` ($16 \le e \le 22$ after K7C + `HamCert`):**
   - **Open `wud` vectors (`u=3`):** `e=16..21`: $1, 4, 10, 20, 34, 52$ (up to 4 $F$-classes).
   - **Partitions reaching $\ge 16$:**
     - `[2,1,1]`: unique $K_5 + K_3 + K_3$ ($e=16$), killed by `SC-cut` on $K_5 + K_3$ alone (hand).
     - `[2,2]`: 24 pairs ($16 \le e \le 20$); 20 killed by `SC-cut`, **4 survivors** (to close by `genU(3)`).
     - `[3,1]`: 443 pairs ($16 \le e \le 20$); 211 killed by `SC-cut`, 192 by `QH`, **40 survivors** (to close by `genU(3)`).
     - `[4]` **8v** ($16 \le e \le 19$): **392 graphs** (`e=19: 2, 18: 43, 17: 108, 16: 239`); `QH` closes 374, leaving **18 survivors** — **18/18 closed by `genU(3)` in 20,502 total nodes**.
     - `[4]` **9v** ($16 \le e \le 22$): **6,140 graphs** (`e=22: 1, 21: 6, 20: 64, 19: 324, 18: 807, 17: 1742, 16: 3196`; 6,139 have $\operatorname{circ} \le 7$). After `SC-cut` (64) and `QH` (5,859), **216 iso-class survivors** remain: **103** are 3-hub ($\tau \le 3$) and **113 are non-3-hub** ($\tau \ge 4$, so `Hub′` no longer suffices uniformly!). Stratified `genU(3)` probe closed **15/15 3-hub** (41,016 nodes) and **15/15 non-3-hub** (23,548 nodes).
   - **Closing idea & enumeration needed:** 2-level individualisation tree `Big34_9` down to $e \ge 16$ (`6a + 2e <= 78`, measured **120,464 nodes / 60,267 leaves / 535 labelled survivors**) + an 8v tree down to $e \ge 16$ + `genU(3)` certificates on the 216 9v + 18 8v + 40 `[3,1]` + 4 `[2,2]` survivors.

6. **$(4, 2)$ — `need e(H-U) >= 7` ($e \le 10$):**
   - **Open `wud` / `ext4` vectors (`u=4`):** `e <= 8`: `wud = 0`; `e = 9`: `wud = 1` $\to$ `ext4 = 0`; `e = 10`: `wud = 7` $\to$ **`ext4 = 2` vectors** (2 $F$-classes: star $K_{1,3}$ with $m=(6,8,8,8)$ and $K_3+K_1$ with $m=(7,7,7,9)$) on the unique graph $Q = K_5$.
   - **Closing idea:** `gen43` closes both vectors in **399 nodes each**.

7. **$(4, 3)$ — `need` with $e(Q) \in 10..17$ (since $e \le 9$ has `ext4 = 0`, $e \ge 18$ is K7C):**
   - **Open `wud` $\to$ `ext4` vectors (`u=4`, $e=10..17$):** `wud` total $2,792 \to$ `ext4` total **$2,726$ raw** (`e=10..17`: $2, 11, 38, 109, 238, 440, 736, 1152$) / **$991$ `Aut(F)`-orbits** (`e=10..17`: $2, 7, 20, 52, 102, 169, 262, 377$). Exact $M_{\text{req}}(10..17) = [8, 7, 7, 6, 6, 6, 6, 5]$.
   - **Component shapes for $T=3$, $10 \le e \le 17$:** **672 graphs total**: `{7}` connected 7v (**626**), `{6}` connected 6v (**32**), `{5,3}` (**12**, of which 3 are killed by `SC-cut`), `{5,2}` (**2**). (`{4,3}` and `{3,3,3}` have $e \le 9$, already closed by `ext4 = 0`!)
   - **Jobs & `QH` filter:** **4,479** `(Q, F)` jobs after `ext4` $\to$ `QH` closes **3,090** (including all 10 graphs at $e=17$!) $\to$ **1,389 open jobs** across **286 distinct $Q$** (`7`: 240, of which 168 have a degree-1 pendant; `6`: 32; `5+3`: 12; `5+2`: 2), totaling **10,235 raw open vectors / 4,888 `Aut(F)`-orbit vectors** (`e=10..16`: $228, 588, 1020, 1196, 918, 676, 262$ orbits).
   - **Closing idea:** `QTree` completeness tree for 7v ($E = 10..16$: **484,178 nodes**), exhaustive `go6` for 6v, `SC-cut` + `gen43` for `5+3`/`5+2`, and **upgraded `gen43` with `Aut(F)` symmetry + incremental `early-R2` pruning** (84/84 stratified sample closed; estimated **~660k orbit leaves** vs. ~6.8M without `early-R2`).

8. **$(5, 0)$ and $(5, 1)$ — `e_out <= 3`:**
   - **Open `w5` vectors:** **`0`** for all $e_{\text{out}} \in \{0, 1, 2, 3\}$. **Closed verbatim by `w5` abstraction.**

9. **$(5, 2)$ — `e_out in 4..10`:**
   - **Lemma-Q regime ($e \in \{8, 9, 10\}$, 5v $Q \supseteq K_5 - 2$):** Plain `Lemma Q + sdr_cycle` leaves `e=8: 0`, `e=9: 1`, `e=10: 25` bad vectors (26 total). Adding two 5-line hand lemmas using `K4D10M.LQPath` (`lq_p3`, `lq_p4`):
     - **Lemma Q3** ($F$-triangle $\{x,y,z\}$ with $n_y \ge 7, n_x, n_z \ge 8$: $x{-}a{-}y{-}b{-}z$ or $w_x{-}x{-}a{-}z{-}w_z$ + `lq_p3` $\implies C_8$): cuts `26` $\to$ `2` vectors (1 `Aut(F)`-orbit at $e=10$: $G[U] = 2K_2 + K_1$, $m=(3,8,3,8,9)$).
     - **Lemma Q3′** ($G[U]$-edge $x{-}y$ + $z \not\sim x,y$ with $n_x,n_y,n_z \ge 8$: $x{-}y{-}a{-}z$ + `lq_p4` or $w_x{-}x{-}y{-}a{-}z$ + `lq_p3` $\implies C_8$): closes the final orbit $\implies$ **`0` residues**.
   - **Non-Lemma-Q regime ($e \in \{4, 5, 6, 7\}$):** `w5` gives $1, 7, 29, 107$ bad vectors $\to$ `ext5 + K4P/K4P′` cuts them to **`0, 1, 11, 52`** (total 64 vectors; $e=4$ closed!). Across all $T=2$ $Q$'s (`e=5`: 7 $Q$'s incl. $K_3+P_3$; `e=6`: 7 $Q$'s incl. $K_3+K_3$; `e=7`: 4 $Q$'s): **292 `(Q, vec)` pairs, 292/292 closed by `genU(NU=5)` in 243,944 total nodes** (before `Aut(F)` or `early-R2`).

10. **$(6, 0)$ and $(6, 1)$ — `e_out in 0..3`:**
    - **$(6, 0)$:** `w6d` bad = **`0`** (verbatim).
    - **$(6, 1)$:** `w6d` bad = `e=1: 2, e=2: 19, e=3: 106` (127 total) $\to$ `ext6 + K4P/K4P′` cuts to **`e=1: 0, e=2: 1, e=3: 25`** (26 vectors on $P_3$ and $K_3$). **26/26 closed by `genU(NU=6)` in 18,582 total nodes.**

11. **$(7, 0)$ — `e_out = 0`, $F \neq \emptyset$:**
    - **Open vectors:** `w70d` bad = **791** (79 $F$-classes) $\to$ `ext7` = **540** (53 $F$-classes) $\to$ `+ K4P/K4P′` = **305 raw / 114 `Aut(F)`-orbits (50 $F$-classes)**. Unlike $\Delta = 10$, `Class 5` kills **0/305** because $\operatorname{cap}_v$ and $r = \min(n)-2$ both dropped by 1.
    - **Closing idea:** The surviving orbits (e.g. $G[U] = (K_6-e)+K_1$, $m=(3,4,4,5,4,4,5)$, or $K_5+2K_1$, $m=(3^5,9,9)$) are blocked by **`C_in` cover constraints + demand counting** (every $w \in N^C(u)$ for $u \notin K$ must cover $C[K]$ with $\ge \tau(C[K])$ edges, exceeding the remaining slot budget $\sum_{v \in K} \operatorname{cap}_v$, or forming a $C_8$ through a Hamilton path of $K$). Needs a **new U-only `C_in`-cover / demand / SL-pigeonhole certificate checker** covering all 114 orbits (or ~15–25 bespoke hand lemmas).

---

## (2) Feasibility, honestly and with numbers

> **Accounting note on module counts:** In `STRC6/k4d10`, the Lean build contains roughly **~7,350 `.lean` modules** across the `Main` + `K4D10Z` dependency closure (`~5,100` in `K4D10G` for `(4,3)`, `~690` in `H8`, `~395` in `Big34_9`, `~344` in `CH`/`LQ`/`K7`, `~800+` in `K4D10F/V/W/X/Y` abstraction trees and assembly), producing **36,895** build artifacts (`.olean`, `.olean.private`, `.ilean`, etc., reported in `VERDICT7`). Below we estimate **`.lean` module counts** transparently via `modules ~ leaves / 100` (at $\le 90$–$100$ certificate leaves per module, respecting the $\le 1000$ MiB VmHWM cap), and note where per-vector `Ctx`/`Main` boilerplate multiplies module count unless vectors are packed per `(Q, F)` job.

### Per-cell search sizes: $\Delta = 10$ vs. $\Delta = 9$ (measured in `/tmp/k4d9/`)

| Cell | $\Delta = 10$ measured size & Lean modules | $\Delta = 9$ measured / sampled size | $\Delta = 9$ est. leaves | $\Delta = 9$ est. Lean modules (`~leaves/100`) | Scaling factor vs. $\Delta = 10$ |
|---|---|---|---:|---:|---|
| **$(0,7)$** | `CH(9..13)`: 3,574+ nodes, 21,657+ $C_8$s (**116 mods**) + `Ladder` | **`SCCyc(9..15)`**: 22 nodes, **15 leaves**, 379 $C_8$s + `Ladder` | **15** | **~5–15** | **~10–50× smaller** |
| **$(1,6)$** | `cor13_edges` (**0** extra mods) | `[3,3]`: 55/55 `SC-cut`; `[6]`: 1,081/1,081 `7+7`, 7/7 `8+6`, 91/91 `12v e=31..32` `SC-cut`; reduces to $U_{\text{sc}}(11) \le 26$ | shared w/ $(2,5)$ | **~100–300** (bridge + `SC-cut`) | New inductive bridge |
| **$(2,5)$** | Unique $K_6 \cdot K_6$ (`LadU.k6k6`, **~5 mods**) | `10v e=25`: 2 (0 surv); **`11v e=25..29`: 882 graphs** (780 `SC-cut`, 99 `QH`, **3 Hub′ surv**); `[4,1]`: 1; `[3,2]`: 123/123 2-core `SC-cut`. Inductive cert via `10v e>=22` (**343 graphs**) $\to$ `9v e>=19` (395 graphs, 21.5k leaves) | ~50k–150k *(unmeasured)* | **~1,000–2,500** *(high uncertainty)* | **~200×** (new 10v/11v list-completeness!) |
| **$(3,3)$** | Hand (K7C, **0** extra mods) | 31 7v graphs: 30 `QH`-closed, 1 surv closed by `genU(3)` in **721 nodes** | ~400 | **~30–80** | New, tiny |
| **$(3,4)$** | `HamCert` 8v (**690 mods**) + `Big34_9` `e>=20` (71 graphs, 34.5k nodes, **17.3k leaves**, **395 mods**, 3 Hub′ surv) | `Big34_9` `e>=16` (**6,140 graphs**): **120,464 nodes, 60,267 leaves** (14,629 `QH`, 535 labelled / **216 iso surv**); 216 9v surv (30/30 sampled closed, est. ~460k nodes raw / ~60k–100k leaves w/ early-R2); 8v `e=16..19` (**392 graphs**, 18/18 surv closed in 20.5k nodes) + 8v tree (~15k–25k leaves); `[3,1]` (443, 40 surv), `[2,2]` (24, 4 surv), `[2,1,1]` (hand) | ~160k–250k | **~2,700–4,400** | **~3–4×** (4.08× 9v tree; 72× more 9v survivors) |
| **$(4,2)$** | Hand (**~10 mods**) | `e<=9`: `ext4 = 0`; `e=10` ($K_5$): **2 vectors**, 399 nodes each | ~300 | **~20–50** | New, tiny |
| **$(4,3)$** *(naive port)* | 368 $Q$, 1,470 jobs $\to$ 82 open / **261 raw vecs** $\to$ 271k nodes, **99k leaves** (**3,944 `V` + 1,163 bridge $\approx$ 5,107 mods**) | 672 $Q$, 4,479 jobs $\to$ 1,389 open / **10,235 raw vecs** $\to$ est. **~30M nodes, ~14.3M leaves** | ~14,300,000 | **~145,000+** | **~30–140× (HARD NO-GO!)** |
| **$(4,3)$** *(w/ `Aut(F)` + `early-R2` + packing)* | *(same baseline: ~5,107 mods)* | **4,888 `Aut(F)`-orbit vecs**; 84/84 sampled closed; **10.34× measured reduction from `early-R2`** $\to$ est. **~660k orbit leaves** + `QTree` ($E=10..16$: **484,178 nodes**, 2.67× $\Delta=10$) + `Cell/Jobs` | **~660k** (`V`) + ~190k (`QT`) | **~7,500–10,000** (`V`, packed) + **~2,200** (`QT`) + **~2,000** (`Cell/Jobs`) = **~12,000–15,000** | **~2.5–3×** (ONLY with `Aut(F)` + `early-R2` + packing!) |
| **$(5,0),(5,1)$** | `w5 = 0` (**~50 mods**) | `w5 = 0` | ~5k | **~50–100** | **~1×** |
| **$(5,2)$** | Lemma Q (`bad=0`); `e<=7`: 8 vecs $\to$ 22 jobs (`K4D10V`) | Lemma Q (`e=8..10`): **0** after hand Q3+Q3′; `e=5..7`: 64 vecs $\to$ **292/292 `(Q,vec)` closed** by `genU(5)` in **243,944 nodes** (~15k–30k leaves w/ `Aut(F)` + `early-R2`) | ~20k–40k | **~400–800** | **~5–10×** (small absolute cost) |
| **$(6,0),(6,1)$** | `w6d`: 0 + 2 (K4P) (`K4D10X`) | `(6,0)`: `w6d = 0`; `(6,1)`: `w6d = 127` $\to$ `ext6+K4P` leaves **26 vecs**, **26/26 closed** by `genU(6)` in **18,582 nodes** (~7k leaves) | ~15k–30k (incl. `w6d` tree) | **~400–700** | **~2–3×** |
| **$(7,0)$** | `w70d = 13` (5 $F$-cls) $\to$ 5 hand lemmas (`K4D10W`) | `w70d = 791` (79 $F$) $\to$ `ext7+K4P` = **305 raw / 114 `Aut(F)`-orbits (50 $F$-cls)**; `Class 5` kills **0/305**. Needs **new `C_in`-cover checker** + larger `w70d` tree | ~80k–250k *(unmeasured)* | **~1,000–3,000** *(high uncertainty)* | **~10–20×** (new checker design required) |
| **Frame / Shared / Interfaces** | `K7C` (168), `LQ` (60), `K4D10M/F/Y` (~250) | Reuse `K7C`, `LQ`, `SL`, `K4P`, `HamCert` verbatim; new `SCCyc` (~10), `SC-cut` (~20), thin interfaces | — | **~500–800** | **~1×** |
| **TOTAL (upgraded pipeline)** | **~7,350 modules** (~36,900 artifacts) | — | **~1.1M–1.5M leaves** | **~18,000–27,500 modules** | **~2.5–3.7× $\Delta = 10$** |

### Does the certificate method scale to $\Delta = 9$?

**Honest answer: NO if transplanted verbatim; YES (borderline, ~2.5–3.7× `K4D10`) ONLY IF three specific compression upgrades are built first.**

1. **Why a verbatim `K4D10` port FAILS:**
   - In `(4, 3)`, `K4D10` ran leaf-only `gen43` on every raw `(Q, F, m)` vector (emitting 1 `Ctx` + 1 `Main` + part modules per vector). At $\Delta = 9$, that gives 10,235 raw vectors and **~14.3M leaves (~145,000+ Lean modules)**—an order of magnitude beyond practical build/review budgets.
   - In `(3, 4)`, `Hub′` only handles 3-hub graphs, whereas 113 of the 216 9-vertex survivors at $e \ge 16$ are **non-3-hub** ($\tau \ge 4$).
   - In `(7, 0)`, 5 hand lemmas closed 13/13 vectors at $\Delta = 10$; at $\Delta = 9$, 114 orbits across 50 $F$-classes survive `w70d + ext7 + K4P/K4P′ + Class 5`.
   - In `(0, 7)`, `CH(9..13)` gives $U(15) \le 48 \ge 43$ (fails!), `CH(14)` gives $45 \ge 43$ (still fails!), and `CH(15)` is **false**!

2. **Why the upgraded certificate method CAN scale (~18k–27.5k modules, ≤ 100 leaves/module, ≤ 1000 MiB/module):**
   - **Upgrade 1 (`SCCyc(9..15)` + `SC-cut`):** Already measured—turns `(0, 7)` from impossible under `CH` into **15 leaves** total, kills `(1, 6)` down to $U_{\text{sc}}(11) \le 26$, and eliminates 780/882 11v graphs in `(2, 5)`.
   - **Upgrade 2 (`Aut(F)` quotienting + incremental `early-R2` pruning + packed `(Q, F)` modules in `gen43`/`genU`):** Measured on the exact 84-vector stratified `(4, 3)` sample—cuts leaves by **2.1× (`Aut(F)`) × 10.34× (`early-R2`) = ~21.7×** (6.83M $\to$ **660k** orbit leaves, killing the 36k–60k node spikes by 18×–180×!). Adding `Aut(Q)` symmetry on the first labelled vertex (especially for the 168/240 pendant 7v $Q$'s) should shave another 1.5–2×. Packing multiple small vectors of the same `(Q, F)` into one `V`-module keeps the module count near `leaves / 80` instead of `leaves / 25`.
   - **Upgrade 3 (Unified `genU` for `(3,4)` survivors + new `C_in`-cover checker for `(7,0)`):** Replacing `Hub′` on the 216 9v + 18 8v `(3,4)` survivors with `genU(NU=3)` already closed 48/48 tested survivors cleanly; and `Big34_9` down to $e \ge 16$ grew only **4.08×** (60,267 leaves, ~1,500–2,000 modules).

3. **Memory-cap feasibility ($\le 1000$ MiB VmHWM):**
   - Every certificate leaf type (`SCCyc`, `Big34_9` weight-chunked $\le 12$, `QTree`, `gen43`/`genU` parts $\le 90$ leaves, `wud`/`w5`/`w6d`/`w70d` trees) has **the exact same per-leaf kernel cost** as `K4D10` (435–894 MiB). The main memory risk is **assembly / dispatcher fan-in** (like `K4D10F.MainC` hitting 1001 MiB before thin private-import interfaces `K4D10Y.I.*` cut it to 826–902 MiB, and `Cell/E*D` hitting >1000 MiB before two-level dispatchers). At ~2.5–3.7× as many modules, **two-level thin private-import interfaces** will be mandatory everywhere (`(4,3)` `Close7E10..E16`, `(3,4)` survivor dispatchers, and `Main`).

### Riskiest cell & the first deciding experiment

- **Riskiest cell: `(4, 3)`** — it accounts for **~55–65% of the entire projected Lean build** (~12k–15k modules out of ~18k–27.5k), and its feasibility rests on extrapolating from an 84-vector sample out of **4,888** `Aut(F)`-orbit vectors.
  - **Two failure modes in `(4, 3)`:** (i) *Completeness failure:* even a single `gen43`-OPEN vector among the remaining 4,804 orbit vectors would prove R1–R5 insufficient at $\Delta = 9$ and require inventing/proving a stronger rule (e.g. Q-edge-aware R6 or 2-step W-cover); (ii) *Heavy-tail leaf blowup:* if un-sampled sparse $Q$'s (e.g. $e=10..12$ or `5+3`) produce heavy-tail vectors exceeding 50k–100k leaves even with `early-R2`, total leaves could exceed 2M (pushing `(4, 3)` past 25k–30k modules).
- **The FIRST experiment that decides `(4, 3)` (run in C in `/tmp/k4d9`, ~2–5 minutes CPU):**
  - Port `gen43` with `early-R2` (+ optional `Aut(Q)` first-vertex symmetry) to C and run **all 4,888 `Aut(F)`-orbit vectors** across all 286 open $Q$'s ($e = 10..16$) exhaustively, recording:
    1. Exact count of `OPEN` vectors (**must be 0** to proceed without new rules).
    2. Exact total certificate leaves and worst-case single-vector leaf count (**target: $\le 1.0\text{M}$ total leaves, max vector $\le 15,000$ leaves**).
- **Immediate follow-up deciding experiments (before writing any Lean):**
  - **Deciding Experiment #2 — Cell `(7, 0)` (second riskiest):** Prototype the U-only `C_in`-cover + demand + SL-pigeonhole checker on all **114 `Aut(F)`-orbits** (50 $F$-classes) surviving `w70d + ext7 + K4P/K4P′`. Gate: **114/114 closed** with total certificate leaves $\le 100\text{k}$ (and check total `w70d` decision-tree leaf count at $\Delta = 9$).
  - **Deciding Experiment #3 — Cells `(2, 5)` & `(1, 6)` list-completeness (third riskiest):** Measure the exact C search-tree size of the inductive `n = 10, e >= 22` (343 graphs) / `n = 11` cut-split certificate for proving $U_{\text{sc}}(11) \le 26$ and classifying $n = 11, e \in \{25, 26\}$ without `geng`. Gate: **$\le 150\text{k}$ leaves** ($\le 2,000$ modules).

---

## (3) Proof & Formalization Plan

### Ordered steps (cheap deciding checks first $\to$ heavy enumeration $\to$ Lean)

1. **Phase 0 — Cheap Deciding Experiments & Paper Closure (CPU-only in `/tmp/k4d9`, ~1–2 h; zero Lean):**
   - **Step 0.1 (`(4, 3)` full sweep — Deciding Gate #1):** Write a C version of `gen43` at $\Delta = 9$ with incremental `early-R2` (+ optional `Aut(Q)` first-vertex symmetry) and run **all 4,888 `Aut(F)`-orbit vectors** across the 286 open $Q$'s ($e = 10..16$). Cross-check soundness on $\ge 5,000$ sampled real graphs (`groundtruth43` analog). Record exact `OPEN` count, total leaves, and max single-vector leaves.
   - **Step 0.2 (`(7, 0)` closure — Deciding Gate #2):** Design and implement a U-only `C_in`-cover + slot-demand + SL-pigeonhole certificate checker for all **114 `Aut(F)`-orbits** (50 $F$-classes) surviving `w70d + ext7 + K4P/K4P′`; verify 0 wrong closures on sampled real graphs, and measure total leaves for both the 114-orbit checker and the $\Delta = 9$ `w70d`/`w6d`/`w5` explicit-witness decision trees.
   - **Step 0.3 (`(3, 4)` full survivor sweep):** Run `genU(NU=3)` with `early-R2` on **all** 216 9-vertex survivors, 18 8-vertex survivors, 40 `[3,1]` survivors, and 4 `[2,2]` survivors; measure the 8-vertex completeness tree (`Big34_8`, $e \ge 16$) in C.
   - **Step 0.4 (`(2, 5)` & `(1, 6)` list-free certificate — Deciding Gate #3):** Write a C prototype for the inductive `SCCyc` + `SC-cut` + `10v (e >= 22)` / `11v (e >= 25)` completeness certificate proving $U_{\text{sc}}(11) \le 26$ and classifying $n = 11, e \in \{25, 26\}$ without `geng`, and measure its exact leaf count.
   - **Step 0.5 (Independent audit gate):** Before any Lean build, a fresh independent re-implementation from prose only verifies `SCCyc(9..15)`, `SC-cut`, `Q3/Q3′`, `early-R2` `gen43`/`genU` (per-vector agreement), and the `(7, 0)` `C_in`-cover checker.

2. **Phase 1 — Heavy Certificate Generation & Mirror Replay (CPU-only):**
   - Emit and Python-mirror-verify all concrete certificate trees and hashes: `SCCyc(9..15)`, `Big34_9` ($e \ge 16$) & `Big34_8`, `QTree` ($E = 10..16$), packed `(4, 3)` `V`-certificates, `(3, 4)`/`(5, 2)`/`(6, 1)`/`(4, 2)`/`(3, 3)` `genU` certificates, `(2, 5)`/`(1, 6)` 10v/11v certificates, and `(7, 0)`/`(6,\cdot)`/`(5,\cdot)` abstraction trees.
   - Prototype **one packed `(4, 3)` `V`-module** (~80–90 leaves across multiple vectors of one `(Q, F)` job) and **one `Big34_9` `e=16` chunked module** in Lean under `c.sh` to confirm VmHWM $\le 900$ MiB before emitting all modules.

3. **Phase 2 — Shared Infrastructure & Low-Risk Lean Cells (target $\le 2,500$ modules):**
   - Build `K4D9S.SCCyc` (15-leaf checker + soundness + $L = 9..15$ certs), `K4D9M.SCBridge` (Mathlib `circumference(H) <= 7`, `Uc_d9` ladder up to $n = 15$, and `SC-cut` cross 2-matching lemma), and `K4D9F` (Tutte–Berge frame at $\Delta = 9$, closing the 23 naive-OK cells + `(0, 7)`).
   - Close all small/medium cells: `(5, 0)`, `(5, 1)`, `(6, 0)`, `(4, 2)`, `(3, 3)`, `(6, 1)`, `(5, 2)` (hand `Lemma Q3 / Q3′` + `genU(5)` for $e = 5..7$).

4. **Phase 3 — High-Volume Lean Cells (one module at a time behind `memacct`, `CAP=1000` MiB, `RESUME=1`):**
   - Build in order of increasing volume:
     1. **`(7, 0)`** (`K4D9W`): `w70d` tree + `C_in`-cover certificate checker & 114-orbit certificates (~1k–3k modules).
     2. **`(2, 5)` & `(1, 6)`** (`K4D9E`): inductive 10v/11v `SC-cut`/`QH`/`Hub′` certificates + $U_{\text{sc}}(11) \le 26$ $\to U_{\text{sc}}(13) \le 33$ (~1.1k–2.8k modules).
     3. **`(3, 4)`** (`K4D9Y`/`K4D9Z`): `Big34_8`, `Big34_9` ($e \ge 16$, ~1.5k–2k modules), `genU(3)` on 216 9v + 18 8v + 40 `[3,1]` + 4 `[2,2]` survivors (~2.7k–4.4k modules total).
     4. **`(4, 3)`** (`K4D9G`): upgraded `check43_sound` (`D = 9`, `early-R2`, `Aut(F)` transport), `QT/E10..E16` (~2.2k modules), packed `V`-modules (~7.5k–10k modules), and two-level `Cell/Jobs` dispatchers (~2k modules).

5. **Phase 4 — Thin-Interface Assembly, Axiom Hygiene & Scratch Rebuild:**
   - Assemble `K4D9.Main` and `K4D9.Thm` (`c8free_strongClique_le_d9`, `…_maxDegree_d9`, `…_fin_d9`) via two-level thin private-import interfaces `K4D9.I.*` (matching `K4D10Y.I.*` / `K4D10F.C43`).
   - Verify `#print axioms` = `[propext, Classical.choice, Quot.sound]`, 0 `sorry`/`admit`/`native_decide`, byte-identical source regeneration, tamper rejection, and full unattended `rebuild_scratch.sh` pass.

---

### What is reused from `K4D10` (read-only vs. versioned copies)

| Component | Source in `K4D10` / upstream | Reuse mode for `K4D9` | Notes |
|---|---|---|---|
| Tutte–Berge, `ν(H) ≤ 7`, accounting | `STRC6/kgen/src` (`/tmp/KGEN`) | **Read-only verbatim** | Fully $\Delta$-free. |
| Dirac, Sharp Lemma, Weight-8 Cycle | `KGLow.{Woodall_Dirac, Step5Bipartite_Sharp, Staircase_Expand}` | **Read-only verbatim** | Fully $\Delta$-free. |
| Lemma K7C + `PathCert` | `K4D10S.{PathCert, PathOKN, K7.*}`, `K4D10M.{K7Path, K7C, K7Count}` | **Read-only verbatim** | Proved for all $\Delta \ge 6$ (`CRITIQUE` E43). |
| Lemma Q + `LQPath` (`lq_p3`, `lq_p4`, `lq_ham`) | `K4D10S.LQ.*`, `K4D10M.{LQPath, LemmaQ}` | **Read-only verbatim** | $\Delta$-free; `lq_p3`/`lq_p4` also power new `Lemma Q3 / Q3′`. |
| `SL`, `K4P`, `K4P′`, `Cyc8`, `Bridge` | `K4D10M.{Cyc8, Bridge, SL, K4P, Classes}` | **Read-only verbatim** | Parameterized by sets/caps; $\Delta$-free. |
| 8-vertex `HamCert` ($U(8) = 19$) | `K4D10Y.{HamCert, H8.*}` | **Read-only verbatim** | $\Delta$-free; proves $e(8\text{v}) \le 19$ directly. |
| `CH(9..13)` & `K4D10M.Ladder` | `K4D10S.CH.*`, `K4D10M.{CHM, D2C, Ladder}` | **Replaced (versioned copy in `K4D9`)** | Replace 116 `CH` modules with 15-leaf `SCCyc(9..15)` + `Uc_d9` ladder up to $n = 15$. |
| `(4, 3)` checker & `QTree` | `K4D10G.*`, `qlist/tree/q43tree.c`, `gen43cert/*` | **Versioned copy in `K4D9G`** | Parametrize `D = 9`, add `early-R2` + `Aut(F)` transport + packed `V`-modules; extend `QT` to $E = 10..16$. |
| `(3, 4)` 9v search & bridge | `K4D10Z.*`, `big9/*` | **Versioned copy in `K4D9Z`** | Lower threshold `e >= 16`, `6a + 2e <= 78`; dispatch 216 survivors to `genU(3)` instead of `Hub′`-only. |
| Frame & `(5,\cdot)/(6,\cdot)/(7,0)` trees | `K4D10F/V/W/X/Y` | **Versioned copy in `K4D9`** | Re-target `D = 9, target = 42`; add `C_in`-cover checker in `K4D9W` and 10v/11v induction in `K4D9E`. |

---

### Expected module counts, build time, and memory risks

- **Expected total scale:** **~18,000 – 27,500 `.lean` modules** (~2.5–3.7× `K4D10`'s ~7,350 modules), dominated by `(4, 3)` (~12k–15k), `(3, 4)` (~2.7k–4.4k), `(7, 0)` (~1k–3k), and `(2, 5)+(1, 6)` (~1.1k–2.8k). At `K4D10`'s observed ~2 s/module sequential build rate (one Lean process at a time behind `memacct`), a full cold rebuild takes **~10–16 hours** (restartable via `RESUME=1`).
- **Memory risks ($\le 1000$ MiB VmHWM cap) & mandatory mitigations:**
  1. **Import fan-in at assembly (`Main`, `Close7`, `Roots`, `(3,4)` survivor dispatchers):** In `K4D10`, public imports of ~6,950 modules pushed `Main`/`MainC` to 1001–1036 MiB. **Mitigation:** mandatory two-level thin private-import interfaces (`K4D9.I.*`, `Close7E10..E16` split into $\le 60$-job sub-dispatchers), keeping every file's transitive public import closure $\le 400$ modules (measured $\le 850$–$950$ MiB in `K4D10`).
  2. **Heavy `decide +kernel` leaves (`Big34_9` QH leaves, `QTree` core checks, `gen43` packed modules):** **Mitigation:** keep `Big34_9` chunk weight $\le 12$ (`qh = 4`, measured 435–619 MiB in `K4D10Z`), split `QTree` cores at `CPM = 6`, and cap `gen43`/`genU` parts at $\le 80$–$90$ leaves (with `early-R2` leaves being cheap bitmask checks like `r2`, not expensive `full` wchecks).
  3. **Large `w70d` / `w6d` / `w5` decision trees:** In `K4D10X`, two trees (`T91`, `T98`) hit the cap until split. **Mitigation:** enforce $\le 80$ leaves per tree sub-module from the start.
  4. **Nondeterministic OOM panics (~250 MiB commit spikes):** Inherit `K4D10`'s 3-retry wrapper in `c.sh`/`cK.sh` and strict `CAP=1000` deletion/logging.

---

### Fallbacks (if a Phase 0 gate fails)

- **Fallback A — `(4, 3)` leaves exceed 1.0M or `gen43`-OPEN vectors appear:**
  1. Add `Aut(Q)` first-vertex symmetry breaking + **pendant reduction** for the 168/240 open 7-vertex $Q$'s that have a degree-1 vertex (a pendant leaf $p$ attached to $v$ has only 1 $C[Q]$-edge, so any $W$-vertex not hitting $v$ must hit $p$, collapsing label choices on $p$).
  2. If any vector is `gen43`-OPEN under R1–R5, strengthen R2/R3 with **joint two-vertex cover demand** (summing over disjoint $W(u), W(v)$ when $u \not\sim v$? Careful: $W(u) \cap W(v)$ can overlap, so bound $|W(u) \cup W(v)| \ge \max(n_W(u), n_W(v)) + \dots$ or use $C[Q]$-aware R6 cycles through two $Q$-vertices).
  3. Last resort for a small number ($\le 50$) of stubborn `(4, 3)` vectors: direct graph-level CNF + verified `LRATK2` (already available on-box, ~2k core clauses/module under 1000 MiB per `LEAN_PLAN` rev 2).
- **Fallback B — `(7, 0)` `C_in`-cover checker leaves some of the 114 orbits open:**
  - Group the remaining orbits by $G[U]$ clique structure ($K_6-e$, $K_5$, $K_4$, $K_3+K_3$) and discharge them by explicit finite-case hand lemmas (generalizing `K4D10M.Class15`), or apply a tiny `W`-type branching certificate checker over the $\le 2^7 = 128$ neighbourhood types in $U$ (only 7 vertices in $U$, so type-level cover/Hall rules are compact).
- **Fallback C — `(2, 5)` / `(1, 6)` inductive 10v/11v tree exceeds budget (> 200k leaves):**
  - Strengthen `SC-cut` to a **biconnected-block strong-clique lemma** (proving directly that any strong clique with $\ge 2$ non-star blocks of total size $\ge 10$ and $\ge 25$ edges contains $C_8$, leaving only 2-connected $10\text{v}/11\text{v}$ graphs—which under `SCCyc` have $\delta \le 3$ and collapse immediately to 3-hub graphs!).
- **Fallback D — Total Lean module count exceeds 35,000:**
  - Deliver a **conditional Lean theorem** first (`c8free_strongClique_le_d9_of_43`, keeping `(4, 3)` or `Big25_11` as explicit hypotheses while formalizing the other 11–12 cells), matching `K4D10`'s staged `le49_of_big9` strategy before committing the final 10–15k modules.

---

### Explicit GO / NO-GO criteria (evaluated at end of Phase 0, before any Lean build)

- **GO** (proceed directly to Phases 1–4 for an unconditional Lean proof of $|C| \le 42$ at $\Delta = 9$) iff **ALL** of the following pass:
  1. **Target sanity:** Still no counterexample $|C| \ge 43$ found (passed in §0).
  2. **`(4, 3)` Gate:** Full C sweep of all 4,888 `Aut(F)`-orbit vectors gives **`0` `gen43`-OPEN vectors**, total leaves **$\le 1.2\text{M}$** (yielding $\le 15\text{k}$ packed `V`-modules), and max single vector $\le 20,000$ leaves.
  3. **`(7, 0)` Gate:** `C_in`-cover / hand lemmas close **114/114** surviving orbits (`0` open) with total `(7, 0)` certificate + `w70d` leaves **$\le 300\text{k}$** ($\le 3,500$ modules).
  4. **`(3, 4)` Gate:** Full sweep closes **100%** of the 216 9v, 18 8v, 40 `[3,1]`, and 4 `[2,2]` survivors with total `(3, 4)` leaves **$\le 350\text{k}$** ($\le 4,500$ modules).
  5. **`(2, 5)` + `(1, 6)` Gate:** List-free inductive 10v/11v completeness certificate compiles in C with **$\le 200\text{k}$** leaves ($\le 2,500$ modules).
  6. **Memory Prototype Gate:** One packed 80-leaf `(4, 3)` `V`-module and one `Big34_9` ($e=16$) chunked module compile under `c.sh` at **$\le 920$ MiB VmHWM**.
  7. **Total Budget Gate:** Sum of measured leaves across all cells projects to **$\le 30,000$ `.lean` modules** ($\le 20$ h sequential build).

- **NO-GO** (stop Lean and invest in new mathematics / stronger structural lemmas first) if **ANY** of the following triggers:
  1. Any counterexample $|C| \ge 43$ is discovered (**TARGET FALSE**).
  2. `(4, 3)` leaves $> 2.5\text{M}$ even after `Aut(F)` + `early-R2` + `Aut(Q)`/pendant reduction, **or** $> 20$ vectors remain `gen43`-OPEN with no clean sound rule closing them.
  3. `(7, 0)` cannot close all 114 orbits solver-free within $\le 500\text{k}$ leaves.
  4. `(2, 5)`/`(1, 6)` list-free 10v/11v completeness exceeds $500\text{k}$ leaves even with Fallback C.
  5. Projected total exceeds **$40,000$ `.lean` modules** (or any irreducible single-leaf `decide +kernel` exceeds $1000$ MiB VmHWM).

---

Status: GO-WITH-RISKS: Target |C| <= 42 passes sanity (best found 42 via hairy K7; G_4^(2) gives 40; G_4^(3) gives 38; ex(n,C8;D<=9) <= 39 for n <= 13). Zero new cells open beyond K4D10's 13 cells, and new lemmas SCCyc(9..15) (15 leaves total) + SC-cut + Lemma Q3/Q3' + early-R2 (10.34x measured reduction on (4,3)) bring the projected Lean build to ~18,000–27,500 modules (~2.5–3.7x K4D10), provided Phase 0 clears three concrete gates before Lean: (1) full 4,888-orbit (4,3) sweep closes 100% within <= 1.2M leaves, (2) a new C_in-cover checker closes all 114 (7,0) orbits, and (3) an inductive 10v/11v list-completeness certificate for (2,5)+(1,6) stays <= 200k leaves.
