Neon brainstorm/review (HP); not a proof; native review pending

# Cap Set Constructions & New Search Routes ($\mathbb{F}_3^{10}$, $\mathrm{PG}(9,3)$, $\mathbb{F}_3^{11}$, $\mathbb{F}_3^{12}$)

Target records (verified against Bierbrauer–Edel 2012 survey, Holden arXiv:2611.19543 Nov 2026):
- $\mathbb{F}_3^7$: $236$ (Calderbank–Fishburn 1994); $\mathrm{PG}(6,3)$: $112$ (upper bound $136$).
- $\mathbb{F}_3^8$: $512$ (FunSearch 2023 = Holden $R_2(H)$); $\mathrm{PG}(7,3)$: **$256$** (FunSearch's $512$-cap $B_+ = R_2(H)$ avoids $0$ and satisfies $-B_+ = B_+$, so $B_+/\{\pm 1\}$ is a $256$-cap in $\mathrm{PG}(7,3)$, beating the 2012 survey's $248$).
- $\mathbb{F}_3^9$: $1104$ (Holden Nov 2026); $\mathrm{PG}(8,3)$: $541$ (Bierbrauer–Edel computer search; Holden's $1104$ is *not* centrally symmetric so it does not quotient to $552$).
- $\mathbb{F}_3^{10}$: $2432 = 2 \times 1216$ from Edel's $1216$-cap in $\mathrm{PG}(9,3)$ (2004).
- $\mathbb{F}_3^{11}$: $5744$ (Holden Nov 2026); $\mathrm{PG}(10,3)$: $2744 = 2^3 \cdot 7^3$ (Bierbrauer–Edel computer search).
- $\mathbb{F}_3^{12}$: $12928 = 2 \times 6464$ from Edel's $6464$-cap in $\mathrm{PG}(11,3)$ (also matched by Holden's $\Phi(K_{236}) = 80\cdot 112 + 32\cdot(112+12) = 12928$).

---

## 0. Reverse-Engineering Edel's $1216$-Cap & Two Exact Exhaustive No-Go Results

Before proposing new routes, we reconstructed Edel's $1216$-cap in $\mathrm{PG}(9,3)$ explicitly and proved two clean negative results that rule out tempting dead ends:

1. **Exact reconstruction of Edel's $1216$-cap in $\mathrm{PG}(9,3)$ (and $6464$ in $\mathrm{PG}(11,3)$):**
   In $\mathrm{PG}(9,3) = \mathbb{P}(\mathbb{F}_3^4 \times \mathbb{F}_3^6)$, let $E_{32} \rtimes A_5$ act on the last $6$ coordinates. Its $9$ orbits on $\mathbb{F}_3^6$ include exactly $6$ cap-orbits: $Z_0=\{0\}$ (size $1$), $E_6$ ($12$), $P$ ($80$), $P'$ ($80$), $Q_1$ ($32$), $Q_{-1}$ ($32$), all closed under negation.
   Take the elliptic quadric $O_{10} \subset \mathrm{PG}(3,3)$ ($x_0^2+x_1^2+x_2^2-x_3^2=0$), partitioned into a $4$-point plane oval $A$ and its $6$-point complement $B$. Assigning fiber $H = P \cup Q_1$ ($112$) to $A$ and $H' = P' \cup Q_1$ ($112$) to $B$, exactly **$8$ external points** of $\mathrm{PG}(3,3) \setminus O_{10}$ lie exclusively on bichromatic secants of $O_{10}$, and those $8$ points form a projective cap $C_8$ in $\mathrm{PG}(3,3)$. Assigning $E_6$ ($12$) to $C_8$ gives:
   $$|K_{1216}| = 10 \cdot 112 + 8 \cdot 12 = 1216 \text{ in } \mathrm{PG}(9,3), \qquad \mathrm{Aut}(K_{1216}) \ge 2^8 \rtimes (S_3 \times A_5).$$
   Doubling gives $2432 = 20\cdot 112 + 16\cdot 12$ in $\mathrm{AG}(10,3)$ (verified with `hp_cap.py:is_cap`).
   *(Similarly, in $\mathrm{PG}(11,3) = \mathbb{P}(\mathbb{F}_3^6 \times \mathbb{F}_3^6)$, Hill's $H_{56}$ gives $56 \cdot 112 = 6272$, and $6464 - 6272 = 192 = 16 \cdot 12$ comes from $16$ bichromatic external points carrying $E_6$.)*

2. **Exhaustive No-Go #1 — Non-symmetric 2-colorings of $C_{20}$ in $\mathrm{AG}(4,3) \times \mathbb{F}_3^6$ cannot beat $2432$:**
   With fibers restricted to $\{H, H', E_6\}$ over $\mathrm{AG}(4,3)$, any cap has $|U_H|+|U_{H'}| \le 20$ (since $0 \in P+P+P'$ forces $U_H \cup U_{H'}$ to be a cap in $\mathrm{AG}(4,3)$). If $|U_H|+|U_{H'}| \le 19$, total size $\le 19\cdot 112 + 20\cdot 12 = 2368 < 2432$. For $|U_H|+|U_{H'}|=20$, $U_H \cup U_{H'} \cong C_{20}$ is unique. Exhaustively checking all $2^{19}$ 2-colorings of $C_{20}$ in $\mathrm{AG}(4,3)$: $52$ colorings give $21$–$25$ bichromatic external points (including $0$), but exact `RC2` MaxSAT on all $32$ distinct external sets of size $\ge 17$ proves the largest cap inside any of them has size at most **$12$** ($2384$). The global max is $16$ (the doubled $1216$-cap $= 2432$).

3. **Exhaustive No-Go #2 — No affine or projective $R_2$ lift of FunSearch's $512$-cap $B_+$ can beat $2432$:**
   Across all $3280$ hyperplanes of $B_+ \subset \mathbb{F}_3^8$, the max central $7$-flat has size $200$ ($16$ hyperplanes) and the max noncentral $7$-flat has size $208$ ($8$ hyperplanes, parallel sections $(208, 208, 96)$). By pigeonhole, any $6$-flat $F$ of size $c \ge 97$ lies in a $7$-flat of size $\ge c + \lceil(512-c)/4\rceil \ge 201$. Pairwise intersecting all $272$ affine $7$-flats of size $\ge 190$ proves exhaustively that **every affine $6$-flat of $B_+$ has size $\le 96$**. Thus for *any* codimension-2 reflection $g$ of $B_+$, $|R_2(B_+, g)| = 4(512 + |C|) \le 4(512 + 96) = 2432$ (and no $z$-only involution even attains $c=96$). Hence $R_2$ at $m=6$ **must** move away from $B_+$ toward a larger central fiber ($|C| \in [76, 98]$; note $C=H(112)$ is too dense, capping $|A|$ at $40$ in our test).

---

## 1. Part (a): Symmetric / Orbit-Union Caps & Kramer–Mesner Groups ($\mathbb{F}_3^{10}$, $\mathrm{PG}(9,3)$, $\mathbb{F}_3^{11}$, $\mathbb{F}_3^{12}$)

### Why Known Record Caps Are $G$-Invariant — And Which Groups Fail vs. Succeed

Every known record ternary cap in $d \ge 5$ has a large automorphism group containing a big **elementary abelian $2$-group** (diagonal sign flips) extended by a permutation/linear group:
- $\mathrm{PG}(5,3)$ Hill $56$-cap: $\mathrm{PSL}(3,4).2$ ($40{,}320$); affine $45$-cap: $\mathrm{PGL}(2,9)$ ($720$); doubled $112$-cap: contains $E_{32} \rtimes A_5$ ($1920$).
- $\mathrm{AG}(7,3)$ Calderbank–Fishburn $236$-cap: $E_{32} \rtimes S_5$ ($3840$); $\mathrm{PG}(7,3)$ $248$-cap: $E_{64} \rtimes S_5$ ($7680$).
- $\mathbb{F}_3^8$ FunSearch $512$-cap $B_+ = R_2(H)$ & $\mathbb{F}_3^9$ Holden $1104$-cap $K = R_2(K_{236})$: diagonal sign flips $E_{16}$ on $z$ $\times$ even sign flips $E_8$ on $v$ ($2^7$ sign flips) $\rtimes$ intertwined coordinate permutations.
- $\mathrm{PG}(9,3)$ Edel $1216$-cap ($\mathbb{F}_3^{10}$ $2432$-cap): contains $2^8 \rtimes (S_3 \times A_5)$ of order $92{,}160$ (verified directly by our Kramer–Mesner solver below!).

#### Crucial Structural Finding: Irreducible Singer Cycles FAIL; Reducible / Parity-Code Monomial Groups SUCCEED

We tested the full Singer group $\mathbb{F}_{3^{10}}^*$ ($3^{10}-1 = 59{,}048 = 8 \cdot 11^2 \cdot 61$; $|\mathrm{PG}(9,3)| = 29{,}524 = 4 \cdot 11^2 \cdot 61$) exhaustively in Python (primitive polynomial $x^{10} + x^3 + x + 2$ over $\mathbb{F}_3$). Among all $24$ subgroups of $\mathbb{F}_{3^{10}}^*$, the **only** cap subgroups (sum-free orbits) of order $\ge 22$ are $C_{22}, C_{44}, C_{61}, C_{122}, C_{244}$ (note $C_{242} = \mathbb{F}_{3^5}^*$ is a subfield, *not* a cap subgroup!). Testing Kramer–Mesner orbit search on the circulant quotient hypergraph $\mathbb{Z}_M$:

| Singer subgroup $H \le \mathbb{F}_{3^{10}}^*$ | $\mathrm{PG}(9,3)$ orbit size | # orbits $M$ | Needed for $>1216$ | Pair-conflict deg in $\mathbb{Z}_M$ | Distinct 3-edge patterns | Greedy max PG(9,3) (AG10) |
|---|---:|---:|---:|---:|---:|---:|
| $C_{244}$ | $122$ | $242$ | $10$ | **$181/241$ (75%)** | $14{,}640$ | $244$ ($488$) |
| $C_{122}$ | $61$ | $484$ | $20$ | $120/483$ (25%) | $25{,}803$ | $488$ ($976$) |
| $C_{44}$ | $22$ | $1342$ | $56$ | $31/1341$ (2.3%) | $29{,}085$ | $506$ ($1012$) |

**Why irreducible Singer cycles fail:** Each orbit is pseudorandomly spread across all $10$ coordinates, so the $\binom{|O|}{2}$ secants of one orbit hit almost every other orbit uniformly (75% pair-conflict density for $C_{244}$, >50% triple-conflict density). By contrast, **reducible / coordinate-block / parity-code monomial groups** concentrate secants with high multiplicity inside a small subset of orbits, leaving large conflict-free subspaces — exactly how Hill's cap and Edel's $1216$-cap achieve high density. *(Note: the famous cyclic $208$-cap in $\mathrm{PG}(4,8)$ uses a **reducible** $C_{q^2-1}$ acting on $\mathbb{F}_{q^2} \oplus \mathbb{F}_{q^2} \oplus \mathbb{F}_q$, not an irreducible $\mathbb{F}_{q^5}^*$ cycle!)*

---

### New General Family: Binary Parity-Code Signed-Support Groups $G = C^\perp \rtimes G_{\mathrm{perm}}$

Let $C \subseteq \mathbb{F}_2^n$ be an **even-weight binary linear code** of dimension $r$, and let $D = C^\perp \le \{\pm 1\}^n$ be the sign-flip subgroup of order $2^{n-r}$ ($\epsilon \in D \iff \prod_{i \in c} \epsilon_i = +1\;\forall c \in C$). Since $C$ is even-weight, $-I \in D$, so $D$ acts on $\mathrm{PG}(n-1, 3)$ with order $2^{n-r-1}$.

**Exact Orbit Structure & Parity-Syndrome Collinearity Theorem (implemented in `neon/km_parity_test.py`):**
1. For each nonempty support $S \subseteq [n]$, let $C|_S = \{c \in C : \mathrm{supp}(c) \subseteq S\}$ of dimension $r_S$. The signings $\{\pm 1\}^S / \{\pm 1\}$ split into $2^{r_S}$ projective $D$-orbits $\mathcal{O}_{S,\sigma}$ indexed by parity syndromes $\sigma \in \mathbb{F}_2^{r_S}$, each of projective size $2^{|S|-r_S-1}$ (affine size $2^{|S|-r_S}$). **Every single $D$-orbit is automatically a cap.**
2. Three $D$-orbits $\mathcal{O}_{S_1,\sigma_1}, \mathcal{O}_{S_2,\sigma_2}, \mathcal{O}_{S_3,\sigma_3}$ (not all identical) contain a projective collinear triple **if and only if**:
   - **Support condition:** No coordinate lies in exactly one of $S_1, S_2, S_3$ (equivalently $S_1 \triangle S_2 \subseteq S_3 \subseteq S_1 \cup S_2$). Let $I_{12}=(S_1\cap S_2)\setminus S_3$, $I_{13}=(S_1\cap S_3)\setminus S_2$, $I_{23}=(S_2\cap S_3)\setminus S_1$.
   - **Parity-syndrome condition:** For every triple $(c_1, c_2, c_3) \in C|_{S_1} \times C|_{S_2} \times C|_{S_3}$ with $c_1 \oplus c_2 \oplus c_3 = 0$,
     $$\sigma_1(c_1) \oplus \sigma_2(c_2) \oplus \sigma_3(c_3) \equiv |c_1 \cap I_{12}| + |c_1 \cap I_{13}| + |c_2 \cap I_{23}| \pmod{2}.$$
   *(This generalizes Hill's weight-$6$/weight-$3$ parity exclusion to **arbitrary** binary codes $C \subseteq \mathbb{F}_2^n$!)*
3. Merging $D$-orbits under any permutation group $G_{\mathrm{perm}} \le \mathrm{Aut}(C) \le S_n$ produces a tiny weighted 3-hypergraph (17–300 variables) solvable by `RC2` MaxSAT or C-ILS on a 2-core box.

#### Exact Benchmarks Run in Python (`neon/km_parity_test.py`) on $\mathrm{PG}(9,3)$ & $\mathrm{PG}(8,3)$

| Group $G = C^\perp \rtimes G_{\mathrm{perm}}$ | Space | Total orbits | Cap-orbits $M$ | Pair / Triple edges | Solver & Time | Best PG (AG doubled) |
|---|---|---:|---:|---:|---|---:|
| **Edel $[10,1,6]_2 + S_3 \times A_5$** | $\mathrm{PG}(9,3)$ | $71$ | **$35$** | $193$ / $213$ | **EXACT `RC2` (13.6s)** | **$1216$ (`2432`)** |
| **SplitEdel $[10,2,4]_2 + S_3 \times A_5$** | $\mathrm{PG}(9,3)$ | $80$ | **$41$** | $180$ / $530$ | ILS (0.8s) | **$1216$ (`2432`)** |
| **SplitEdel $[10,2,4]_2 + C_2 \times A_5$** | $\mathrm{PG}(9,3)$ | $116$ | **$77$** | $768$ / $2486$ | ILS (1.4s) | **$1216$ (`2432`)** |
| **SplitEdel $[10,2,4]_2 + \mathrm{id} \times A_5$** | $\mathrm{PG}(9,3)$ | $152$ | **$101$** | $995$ / $5109$ | ILS (2.2s) | **$1216$ (`2432`)** |
| Edel $[10,1,6]_2 + S_4 \times A_5$ | $\mathrm{PG}(9,3)$ | $44$ | $17$ | $52$ / $36$ | EXACT `RC2` (0.1s) | $896$ ($1792$) |
| SplitEdel $[10,2,4]_2 + S_4 \times A_5$ | $\mathrm{PG}(9,3)$ | $53$ | $23$ | $54$ / $102$ | EXACT `RC2` (5.2s) | $944$ ($1888$) |
| Edel $[10,1,6]_2 + V_4 \times A_5$ | $\mathrm{PG}(9,3)$ | $62$ | $35$ | $235$ / $243$ | EXACT `RC2` (0.9s) | $1072$ ($2144$) |
| **$K_5$ even-cycle $[10,5,4]_2 + F_{20}$** *(non-Hill!)* | $\mathrm{PG}(9,3)$ | $148$ | **$93$** | $2786$ / $1781$ | ILS (9.7s) | **$1056$ (`2112`)** |
| **$K_5$ cut $[10,4,4]_2 + D_{10}$** *(non-Hill!)* | $\mathrm{PG}(9,3)$ | $199$ | **$188$** | $10741$ / $18685$ | ILS (5.8s) | **$1040$ (`2080`)** |
| $K_5$ cut $[10,4,4]_2 + F_{20}$ | $\mathrm{PG}(9,3)$ | $105$ | $62$ | $1380$ / $378$ | ILS (1.9s) | $960$ ($1920$) |
| $K_5$ cut $[10,4,4]_2 + S_5$ | $\mathrm{PG}(9,3)$ | $52$ | $17$ | $74$ / $18$ | EXACT `RC2` (0.9s) | $832$ ($1664$) |
| 5-pairs $[10,4,4]_2 + F_{20}$ | $\mathrm{PG}(9,3)$ | $119$ | $59$ | $1130$ / $326$ | ILS (2.6s) | $736$ ($1472$) |
| Hill+Hill $[10,2,6]_2 + S_4\times 2\times S_4.2$ | $\mathrm{PG}(9,3)$ | $52$ | $23$ | $141$ / $59$ | EXACT `RC2` (0.2s) | $640$ ($1280$) |
| PG(8,3): Edel $[9,1,6]_2 + S_3 \times A_5$ | $\mathrm{PG}(8,3)$ | $35$ | $17$ | $52$ / $36$ | EXACT `RC2` (0.0s) | $512$ (rec $541$) |
| PG(8,3): $3\times 3$ squares $[9,4,4]_2 + C_3^2.2$ | $\mathrm{PG}(8,3)$ | $71$ | $33$ | $301$ / $119$ | ILS (0.8s) | $496$ (rec $541$) |

*(Here `SplitEdel` = $\langle 0000001111, 1111110000 \rangle$, adding a parity check on the 4-block to split weight-4 orbits; notice it strictly improved `S4xA5` from $896\to 944$ and contains Edel's $1216$ with $41$–$101$ cap-orbits!)*

---

### Top Concrete Prescribed Groups Recommended for 2-Core C-ILS / SAT Search

1. **Relaxing $A_5$ inside `SplitEdel` & 3-Parity Extensions ($\mathrm{PG}(9,3) > 1216$):**
   - Take $C = [10,2,4]_2$ (`SplitEdel`) or **$C = [10,3,4]_2 = \langle 0000001111, 1111110000, 0000111100 \rangle$** (adding a parity check *inside* the 6-block!) and relax $A_5$ on the 6 coords to **$D_{10}$ (order $10$)**, **$A_4$ (order $12$)**, or **$S_3$ (order $6$)**, paired with $S_3$ or $C_3$ or $D_8$ on the 4-block.
   - *Orbit count:* $\sim 180$–$450$ cap-orbits (**strictly contains Edel's $1216$-cap**, so C-ILS / `hg_ils` starts at **$1216$** with room to break $A_5$!).
   - *Feasibility:* Hypergraph builds in $<2$s in Python (`km_parity_test.py`) and feeds straight into `capset/hg_ils` (runs millions of kicks/min on 1 core).

2. **Non-Hill Binary Codes with $D_{10} / C_5 / A_4$ on $n=10$ ($\mathrm{PG}(9,3) > 1216$):**
   - Our first non-Hill try (`K5 evcyc [10,5,4] + F20`, $93$ cap-orbits) jumped straight to **$1056$ (`2112`)** in 9.7s of raw Python!
   - Concrete next candidates (all with $150$–$500$ cap-orbits, completely disjoint from Hill's basin):
     - **$K_5$ even-cycle $[10,5,4]_2 + D_{10}$** (~$260$ cap-orbits) and **$K_5$ cut $[10,4,4]_2 + C_5$** (~$360$ cap-orbits).
     - **Shortened extended Hamming $[10,4,4]_2$ / Best-known even-weight $[10,5,4]_2$ & $[10,6,3]_2^{\text{even}}$ codes** with cyclic $C_5$ or $D_{10}$ symmetry (on two 5-cycles, i.e., **quasi-cyclic of index 2**!).
     - **Affine (non-central) odd-weight codes** in $\mathbb{F}_3^{10}$: e.g. $C = \langle 1111100000, 0000011111 \rangle$ ($[10,2,5]_2$) $+ D_{10} \times D_{10}$ or $(C_5 \times C_5) \rtimes C_2$ (~$150$–$300$ orbits in $\mathbb{F}_3^{10}$, NOT forced to be centrally symmetric!).

3. **Non-Monomial Reducible Elliptic-Quadric Groups ($\mathrm{PG}(9,3) > 1216$):**
   - The elliptic quadric $O_{10} \subset \mathrm{PG}(3,3)$ has $\mathrm{Aut}(O_{10}) = \mathrm{PGO}^-(4,3) \cong \mathrm{PGL}(2,9).2$ (order $1440$), containing a **non-monomial $C_5$** acting freely on $\mathrm{PG}(3,3)$ in **$8$ orbits of size $5$**!
   - **Group 3a:** $G = C_5 \times (E_{32} \rtimes A_5)$ on $\mathbb{P}(\mathbb{F}_3^4 \oplus \mathbb{F}_3^6)$: only $8 \times 6 + 5 = \mathbf{53}$ cap-orbit variables! (Tests whether a $5$-fold symmetric assignment of $\{P, P', Q_1, Q_{-1}, E_6\}$ over $\mathrm{PG}(3,3)$ beats $1216$ — note $1216 \equiv 1 \pmod 5$, whereas $1220, 1225$ are multiples of $5$!). Even richer: relax $A_5 \to D_{10}$ or $C_5$ on the 6-block ($\sim 200$–$400$ orbits).
   - **Group 3b:** $G = (C_{10} \times C_{10} \times C_4)/\pm$ acting block-diagonally on $\mathbb{P}(\mathbb{F}_{81} \oplus \mathbb{F}_{81} \oplus \mathbb{F}_9)$ (order $200$ in $\mathrm{PG}(9,3)$): $\sim 200$–$250$ orbits (combining two $O_{10}$-compatible $C_5$'s!).
   - **Group 3c:** Reducible Singer product $G = (C_{22} \times C_{22})/\pm$ on $\mathbb{P}(\mathbb{F}_{3^5} \oplus \mathbb{F}_{3^5})$ (order $242$ in $\mathrm{PG}(9,3)$): since $C_{22} \le \mathbb{F}_{3^5}^*$ IS a cap subgroup (11-cap in $\mathrm{PG}(4,3)$!), $\mathrm{PG}(9,3)$ decomposes into $11 + 11 + 242 = \mathbf{264}$ projective orbits ($22$ axis orbits of size $11$ + $242$ bulk orbits of size $121$; need $10$ bulk + $1$ axis $= 1221 > 1216$!).

4. **Dimensions 9, 11, and 12 (Often Easier Than $\mathbb{F}_3^{10}$!):**
   - **$\mathrm{PG}(8,3) > 541$ ($9841$ points — 1/3 the size of $\mathrm{PG}(9,3)$!):** Our quick test already hit $512$ in $0.0$s with only $17$ orbits (`Edel [9,1,6] + S3xA5`) and $496$ in $0.8$s with `3x3sq [9,4,4] + C3xC3.2` ($33$ orbits). Next steps: (i) relax $A_5 \to D_{10} / A_4 / S_3$ in `[9,1,6]` (~$150$–$300$ orbits), (ii) reducible $C_{13} \rtimes C_3$ (order $39$) acting on $\mathbb{P}(\mathbb{F}_{27}^3)$ ($\approx 253$ orbits of size $13$ or $39$ — $541$ is $13\cdot 41 + 8$!). Any $\mathrm{PG}(8,3)$ cap $\ge 553$ also beats Holden's $1104$ in $\mathbb{F}_3^9$!
   - **$\mathrm{PG}(11,3) > 6464 \implies \mathbb{F}_3^{12} > 12928$ ($12 = 6 + 6$):** Prescribe $G = E_{32} \times (E_{32} \rtimes A_5)$ on $\mathbb{P}(\mathbb{F}_3^6 \times \mathbb{F}_3^6)$: the first factor has $64$ orbits on $\mathrm{PG}(5,3)$ and the second has $6$ cap-orbits on $\mathbb{F}_3^6$, giving only **$64 \times 6 + 6 = 390$** orbit variables — **strictly containing Edel's $6464$-cap** ($56 \cdot 112 + 16 \cdot 12 = 6464$, leaving huge slack since $16 \ll 56$)!
   - **$\mathrm{PG}(10,3) > 2744$ ($n=11$, record $2744 = 2^3 \cdot 7^3$):** Try (i) $G = E_{32} \rtimes A_5$ on $6$ coords with free $\mathrm{PG}(4,3)$ ($121 \times 6 + 5 = 731$ orbit vars), (ii) binary parity code $[11,5,4]_2$ (shortened extended Golay / Hamming) $+ C_{11}$ or $F_{55}$ ($\sim 100$–$300$ orbits), or (iii) order-$7$ symmetry on $\mathbb{F}_3^6$ (since $7 \mid 3^6-1 = 728$) $\times$ sign flips on $\mathbb{F}_3^5$ (motivated by $7^3 \mid 2744$!).

---

## 2. Part (b): Projective, Higher-Order, and Complementary-Rule Lifts

### Idea B1: Projective Reflection Lift $PR_2$ (Half-Size Search Space; Hit `2304` in 3.3s Unseeded!)

**Quotient Observation:** Any affine cap $K \subset \mathbb{F}_3^d \setminus \{0\}$ with $-K = K$ quotients to a projective cap $\bar{K} = K/\{\pm 1\} \subset \mathrm{PG}(d-1,3)$ of size $|K|/2$. In particular, FunSearch's $512$-cap $B_+ = R_2(H)$ yields a **$256$-cap $\bar{B} \subset \mathrm{PG}(7,3)$**.

**Construction $PR_2$:** Let $S \subset \mathrm{PG}(m+1,3) = \mathbb{P}(\mathbb{F}_3^2 \times V)$ be a projective cap invariant under the projective involution $g([q:v]) = [-q:v] = [q:-v]$, with fixed subspaces $H_0 = \{[0:v]\} \cong \mathrm{PG}(m-1,3)$ and $L_\infty = \{[q:0]\} \cong \mathrm{PG}(1,3)$.
- $C_0 = \{[v] \in \mathrm{PG}(V) : [0:v] \in S\}$, double cover $\tilde{C}_0 \subset V \setminus \{0\}$ ($|\tilde{C}_0| = 2|C_0|$).
- $A_i = \{v \in V : [d_i:v] \in S\}$ ($i=1..4$, $d_i \in \mathrm{PG}(1,3)$): automatically $-A_i = A_i$ and an affine cap.
  - **Dichotomy:** If $0 \in A_i$ and $v \in A_i \setminus \{0\}$, then $0 + v + (-v) = 0$ fails the cap property; thus either $A_i = \{0\}$ (size $1$) or $0 \notin A_i$, so $\bar{A}_i = A_i/\{\pm 1\} \subset \mathrm{PG}(V)$ is a projective cap of size $|A_i|/2$.

Let $\bar{E} = \{e_1,e_2,e_3,e_4\} \subset \mathrm{PG}(3,3)$ and $\bar{F}_i = F_i/\{\pm 1\} \subset \mathrm{PG}(3,3)$ (each of size $4$). Define:
$$PR_2(C_0; A_1,\dots,A_4) = (\bar{E} \times \tilde{C}_0) \;\cup\; \bigcup_{i=1}^4 (\bar{F}_i \times A_i) \;\subseteq\; \mathrm{PG}(m+3, 3).$$

**Exact intrinsic compatibility conditions:**
1. $C_0 \subset \mathrm{PG}(V)$ is a projective cap; each $A_i$ is $\{0\}$ or the double cover of a projective cap $\bar{A}_i \subset \mathrm{PG}(V)$.
2. $0 \notin \tilde{C}_0 + A_i + A_i$ ($i=1..4$): in $\mathrm{PG}(V)$, $C_0 \cap \bar{A}_i = \emptyset$ and no projective line contains a triple of type $(C_0, \bar{A}_i, \bar{A}_i)$.
3. $0 \notin A_i + A_j + A_k$ ($i,j,k$ distinct): in $\mathrm{PG}(V)$, $\bar{A}_i \cap \bar{A}_j \cap \bar{A}_k = \emptyset$, no projective line contains $(\bar{A}_i, \bar{A}_j, \bar{A}_k)$, and if $A_i=\{0\}$ then $\bar{A}_j \cap \bar{A}_k = \emptyset$.

**Size formula:**
$$|PR_2| = 8|C_0| + 4\sum_{i=1}^4 |A_i| = 4(|S| + |C_0|) \text{ in } \mathrm{PG}(m+3,3).$$
When $0 \notin A_i$, $|PR_2| = 8\big(|C_0| + \sum_{i=1}^4 |\bar{A}_i|\big)$ in $\mathrm{PG}(m+3,3)$, doubling to $16\big(|C_0| + \sum |\bar{A}_i|\big)$ in $\mathrm{AG}(m+4,3)$. *(Note: $[0:C_0]$ cannot be appended on top of $\bar{E}\times\tilde{C}_0$ because $(0,v)+(e_1,v)-(e_1,-v)=0$.)*

**Computational Test & Huge Feasibility Win at $m=6$ ($\mathrm{PG}(9,3)$ / $\mathbb{F}_3^{10}$):**
- Full $PR_2$ at $m=6$ searches over $\mathrm{PG}(5,3)$ ($364$ points $\times 5 = 1820$ vars — **half** the $3645$ vars of affine $R_2$!), needing sum $\ge \mathbf{153}$ for $1224$ in $\mathrm{PG}(9,3)$ / **$2448$** in $\mathbb{F}_3^{10}$.
- Prescribing $E_{32}/\{\pm 1\}$ (order $16$) on $\mathrm{PG}(5,3)$ reduces the $364$ points to **only $64$ cap-orbits** ($320$ variables!).
- **Light Python test result (15s unseeded bitmask ILS on the $64$ orbits):** In **3.3 seconds from scratch** (zero seeds!), it jumped to **`sum = 144` $\implies 1152$ in $\mathrm{PG}(9,3)$ / `2304` in $\mathbb{F}_3^{10}$** (independently verified `ok=True, size=2304` via `hp_cap.py:is_cap`), matching `RESULTS.md`'s best seeded $R_2$ run with a **brand-new asymmetric fiber profile `[32, 24, 24, 32, 32]`** (and reaching $|C_0|=40$ = $80$ affine pts in other runs!).
- **Immediate action for 2-core C-ILS / SAT:** Run `CaDiCaL` SAT (`sum >= 145`, then `153`) or `hg_ils` on (i) the $64$-orbit $E_{32}/\pm$ space ($320$ vars), (ii) its $90$-orbit $[6,2,4]_2$ refinement, and (iii) the full $364$-point $\mathrm{PG}(5,3)$ $PR_2$ space ($1820$ vars) seeded at `[32,24,24,32,32]`!

---

### Idea B2: General Complementary-Rule Product Caps ($L_4$, Flipped $L_4^*$ Seeded at `2432`, Anti-Rainbow $\Phi^*$)

**Theorem (Complementary-Rule Product Cap):** Partition the set $\mathcal{M}_3(t)$ of non-monochromatic 3-multisets of $\{0,\dots,t-1\}$ into $\mathcal{M}_3(t) = \mathcal{A} \sqcup \mathcal{B}$. If caps $X_0,\dots,X_{t-1} \subset \mathbb{F}_3^K$ have every collinear triple in $\bigcup X_i$ (and any multi-label overlap) in $\mathcal{A}$, and caps $S_0,\dots,S_{t-1} \subset \mathbb{F}_3^m$ avoid all zero-sum triples with label multiset in $\mathcal{A}$ (allowing equal $s_r$), then $\bigcup_{i=0}^{t-1} (X_i \times S_i) \subset \mathbb{F}_3^{K+m}$ is a cap of size $\sum |X_i||S_i|$. *(Pairwise overlaps $X_i \cap X_j \ne \emptyset$ are allowed whenever $S_i \cup S_j$ is a cap and $S_i \cap S_j = \emptyset$.)*

| Construction | Allowed on carrier $\mathbb{F}_3^K$ ($\mathcal{A}$) | Forbidden on fiber $\mathbb{F}_3^m$ ($\mathcal{A}$) | Size formula & Python test results |
|---|---|---|---|
| **Rainbow ($\Phi$, Holden)** | $\{012\}$ | $0 \notin S_0+S_1+S_2$ | Tested in `RESULTS.md` (capped $\le 2360$ at $K=4$) |
| **Anti-Rainbow ($\Phi^*$)** | All 6 non-rainbow types | All 6 non-rainbow types (e.g. $P, Q_1, Q_{-1}$) | $80|X_0|+32|X_1|+32|X_2|$. Tested: $K=4 \to 2240$ (`[20,16,4]`); $K=5 \to 4528$ (`[41,38,1]`, vs $5744$). Sumset $-(X_0+X_1)$ forces $|X_2|\to 0$, collapsing to $112\cdot r_3(K)$ — **not competitive**. |
| **Order-4 Rotation Lift $L_4$** ($C_4=\langle i\rangle$ on $\mathbb{F}_3^2$) | $\{011, 022, 112, 122\}$ (4 types) | $0 \notin C+A_i+A_i$, $0 \notin A_1+A_1+A_2$, $0 \notin A_1+A_2+A_2$ | At $K=4$: max $(|X_0|,|X_1|,|X_2|)$ hit $(4, 20, 16)$ ($2336$ for $W=(80,56,56)$). On $\mathbb{F}_3^6$ fibers ($A_1\sqcup A_2 = H$), point-exclusion $-(A_1+A_1)\cup-(A_2+A_2)$ leaves only $32$–$48$ pts for $C$ (max $|C|=32$ for $P+Q_1$). |
| **Flipped $L_4^*$ (HIGH PRIORITY!)** | **Put $\mathcal{B}$-side $(16, 8, 12)$ on $\mathbb{F}_3^4$ and $\mathcal{A}$-side $(X_0, X_1, X_2)$ on $\mathbb{F}_3^6$!** | On $\mathbb{F}_3^6$: caps $X_0, X_1, X_2$ ($X_1\cap X_2$ allowed, $X_0\cap(X_1\cup X_2)=\emptyset$) forbidding ONLY $\{001, 002, 012\}$ + mono! | **$16|X_0| + 8|X_1| + 12|X_2|$ in $\mathbb{F}_3^{10}$!** Using $(C, A_1, A_2)=(16,8,12)$ from Edel's $O_{10}$ in $\mathbb{F}_3^4$, **the seed $(E_6, H, H')$ ALREADY EQUALS `2432`** (verified via `hp_cap.py:is_cap`)! 20s Python random-kick ILS (14k iters) held at `2432` because $H+H'$ has high multiplicity ($\sim 16$–$20$ per point outside $E_6$). **New search move:** *targeted insertion* — pick $z \notin X_0$, solve min-weight vertex cover of the bipartite conflict graph $M_z = \{(x_1, x_2) \in X_1\times X_2 : x_1+x_2+z=0\}$ (cost $8$ per $X_1$, $12$ per $X_2$), insert $z$ ($+16$), and refill $X_1, X_2$! (Also works in $\mathrm{PG}(11,3)$ with $(16, A, B)$ from $H_{56}$!) |

---

### Idea B3: Order-3 Cyclic-Shift Lift $L_3$ & $C_6 = C_3 \times C_2$ Lift on $\mathbb{F}_3^3$

Over $\mathbb{F}_3$, any order-3 linear map is unipotent ($(g-I)^3=0$):
- **Transvection $J_2$** $(q_1,q_2) \mapsto (q_1, q_2+q_1)$: non-fixed orbits are lines $\{(1,0),(1,1),(1,2)\}$ — **impossible** in any cap.
- **3-cycle $J_3$** $\sigma(q_1,q_2,q_3) = (q_2,q_3,q_1)$ on $\mathbb{F}_3^3$: orbit sum is $(a+b+c)(1,1,1)$, so the $2$ non-fixed orbits on $\{\sum q_i = 0\}$ are collinear (forbidden), while all **$6$ orbits on $\{\sum q_i \ne 0\}$ are non-collinear $3$-caps**, plus $3$ fixed points $z_0=(0,0,0), z_1=(1,1,1), z_2=(2,2,2)$.
- **Combined with negation ($C_6 = C_3 \times C_2$ on $\mathbb{F}_3^3$):** Exactly **$5$ valid cap-orbits** covering $21/27$ points of $\mathbb{F}_3^3$:
  - $z_0 = \{0\}$ (size $1$), $F_0 = \{\pm(1,1,1)\}$ (size $2$), and three $6$-caps $B_1 = \{\pm e_i\}$, $B_2 = \{\pm(1,1,0),\text{cyc}\}$, $B_3 = \{\pm(2,1,1),\text{cyc}\}$ (size $6$ each).
  - **Source size formula** for $C_6$-symmetric $S \subset \mathbb{F}_3^3 \times V$: $|S| = |C_0| + 2|D_0| + 6(|A_1| + |A_2| + |A_3|)$.
  - **Exact verified allowed carrier triples (11 types, vs. 8 in Holden's $R_2$!):**
    $$\{z_0 F_0 F_0,\; z_0 B_1 B_1,\; z_0 B_2 B_2,\; z_0 B_3 B_3,\; F_0 B_1 B_2,\; F_0 B_1 B_3,\; F_0 B_2 B_3,\; B_1 B_1 B_2,\; B_1 B_2 B_3,\; B_1 B_3 B_3,\; B_2 B_2 B_3\}.$$
  - **Exact lift size formula** with carrier sets $(X_{z_0}, X_{F_0}, X_{B_1}, X_{B_2}, X_{B_3}) \subset \mathbb{F}_3^K$:
    $$|L_{C_6}| = |X_{z_0}||C_0| + |X_{F_0}||D_0| + \sum_{i=1}^3 |X_{B_i}||A_i| \quad \text{in } \mathbb{F}_3^{K+m}.$$
  - **Why interesting:** Unlike $R_2$ (which forbids all $\{i,i,j\}$), $C_6$ allows $B_1 B_1 B_2$, $B_2 B_2 B_3$, and $B_1 B_3 B_3$ (a cyclic tournament on $\{B_1,B_2,B_3\}$!), allowing larger carrier packings in $\mathbb{F}_3^5$ or $\mathbb{F}_3^6$ (feed directly to `carriers_sat.py` / `hg_ils` replacing `allowed(t)` with these $11$ types!). *Feasibility:* On $K=5$ ($243$ pts), $5$-label carriers take minutes in `hg_ils`; paired with $m=5$ ($K_{236}$ or $C_6$-symmetric $\mathbb{F}_3^8$ cap) it targets $\mathbb{F}_3^{10}$ directly.

---

### Idea B4: Codimension-3/4 Reflection Lifts ($R_3, R_4$) — Why $R_2$ Is Uniquely Sharp in Small $d$

Negating $k$ coordinates $g(q,v)=(-q,v)$ on $\mathbb{F}_3^k \times V$ gives $1 + (3^k-1)/2$ orbits ($C$ and $A_p$ for $p \in \mathrm{PG}(k-1,3)$), with allowed carrier triples $\{0,p,p\}$ and collinear $\{p,q,r\}$ in $\mathrm{PG}(k-1,3)$. For $k=2$, the $4$ points of $\mathrm{PG}(1,3)$ match the $[4,2,3]_3$ code (weight $1$ vs. weight $3$ in $\mathbb{F}_3^4$), giving Holden's $E, F_1..F_4$ with zero overhead. For $k=3$ ($13$ points of $\mathrm{PG}(2,3)$), no $[6,3,4]_3$ code exists (since $m_2(2,3)=4$), so uniform signed-support carriers need $K \ge 13$ — making $R_3$ mainly an asymptotic or unstructured-carrier-search tool rather than a clean $+3$-dim formula for $\mathbb{F}_3^{10}$.

---

## 3. Part (c): 2025–2026 Literature Check on Small-Dimensional Ternary Caps

Checked via public `arxiv.org/abs` queries (obeying the network policy):

1. **Matthew Holden, *Large caps in $\mathbb{F}_3^9$ and $\mathbb{F}_3^{11}$*, arXiv:2611.19543 (Nov 8, 2026):** $r_3(9) \ge 1104$ ($R_2(K_{236})$) and $r_3(11) \ge 5744$ (non-central $45$-section $\Phi(H)$). Explicitly confirms $r_3(7)\ge 236$, $r_3(8)\ge 512$, $r_3(10)\ge 2432$ remain unchanged.
2. **Anthony Kable, Melissa Mills, David J. Wright, *Subgroups of Finite Fields As Cap Sets*, arXiv:2604.26989 (Apr 2026):** Studies multiplicative subgroups of $\mathbb{F}_{q^n}^*$ forming cap sets (including $\mathbb{F}_{243}, \mathbb{F}_{729}$). Directly aligns with our $\mathbb{F}_{3^{10}}^*$ subgroup analysis in Part (a).
3. **ZeHua Lu, *A Constructive Lower Bound for the Growth Constant of Ternary Cap Sets*, arXiv:2611.30110 (Nov 23, 2026):** Pushes asymptotic capacity $\Lambda > 2.22920646813$ via 14-step closed-walk recursive synchronization, $2\times 2$ transfer matrices, and 7D cross-layer filling (subsequently nudged to $2.2296$ in `teorth/optimizationproblems` PR #525, Dec 3, 2026). Costs ~1000 dimensions per recursive layer — **does not** touch small $d \le 12$.
4. **X-evolve (arXiv:2508.07932, Aug 2025) & AlphaEvolve (2025):** X-evolve pushed partial admissible sets to $C \ge 2.2203$ (asymptotic); AlphaEvolve / Georgiev–Tao (2025) surveyed dozens of extremal benchmarks without any arXiv-reported improvement to small-dim $r_3(7..12)$ or $\mathrm{PG}(d,3)$ caps.
5. **Projective $\mathrm{PG}(7,3) \ge 256$ observation:** Immediate corollary of FunSearch's $512$-cap $B_+ = R_2(H)$ being centrally symmetric without $0$ (improves Bierbrauer–Edel 2012 Table 1's $248$).

**Explicit uncertainty caveat:** Under the network restriction, we only queried public `arxiv.org/abs` pages and did *not* crawl Yves Edel's personal homepage (`yvesedel.de`), finite-geometry journals (*Designs, Codes and Cryptography*, *Finite Fields and Their Applications*), Zenodo, or `leapsinbounds.org`. Thus we **cannot be 100% certain** whether a non-arXiv note in 2025–2026 updated $\mathrm{PG}(8,3)>541$, $\mathrm{PG}(10,3)>2744$, or $\mathrm{PG}(11,3)>6464$ (or explicitly recorded $\mathrm{PG}(7,3)\ge 256$), though both Holden (Nov 2026) and `PLAN.md` (Dec 5, 2026) confirm $r_3(10) \ge 2432$ is still the standing record.

---

## 4. Prioritized Action Queue for the 2-Core Box (Ranked by Leverage)

1. **`PR_2` on $\mathrm{PG}(5,3)$ ($E_{32}/\pm$, $320$ vars $\to$ $[6,2,4]_2$, $450$ vars $\to$ full $1820$ vars):** Already hit `2304` in 3.3s unseeded Python with a new profile `[32,24,24,32,32]`. Run `CaDiCaL` SAT (`sum >= 145` / `153`) and `hg_ils` — cleanest direct shot at **$2448$** in $\mathbb{F}_3^{10}$.
2. **Parity-Code Kramer–Mesner (`neon/km_parity_test.py` $\to$ `capset/hg_ils`):**
   - (a) `SplitEdel [10,2,4]` / `[10,3,4]` with $A_5$ relaxed to $D_{10} / A_4 / S_3$ ($180$–$450$ cap-orbits, strictly containing Edel's $1216$!).
   - (b) Non-Hill `$K_5$ evcyc [10,5,4] + D10` / `$K_5$ cut + C5` / quasi-cyclic $[10,5,4]_2 + C_5$ (already at $1056/2112$ in 9.7s!).
   - (c) **$\mathrm{PG}(11,3) > 6464$ ($\mathbb{F}_3^{12} > 12928$)** via $E_{32} \times (E_{32}\rtimes A_5)$ ($390$ orbit vars, strictly containing Edel's $6464$!) and **$\mathrm{PG}(8,3) > 541$** via `[9,1,6]` with $D_{10}/A_4$ or $C_{13}\rtimes C_3$.
3. **Targeted-Insertion $L_4^*$ on $\mathbb{F}_3^6$ (weights $(16,8,12)$, starting at Edel `2432`):** Replace random kicks with exact min-weight bipartite vertex-cover deletions of $M_z$ to test inserting a 13th point into $X_0$.
4. **Non-monomial $C_5 \times (E_{32}\rtimes A_5)$ on $\mathbb{P}(\mathbb{F}_3^4 \oplus \mathbb{F}_3^6)$ ($53$ vars) and $C_6$ 11-type carriers in $\mathbb{F}_3^5$:** Cheap ($<5$ min each) checks of completely new algebraic symmetries.

---

## 5. Addendum (12:24): Singer Confirmation, Relaxed-$A_5$ / Bridge Parity Codes, and $L_4^*$ Barrier Height

1. **Cross-confirmation on cyclic Singer groups:** The team's independent test on $\mathbb{F}_{3^{10}}^*$ (`d=11+Frobenius -> 671`, `d=61 -> 610` in $\mathrm{PG}(9,3)$) independently confirms our Part (a) analysis ($C_{244}\to 244$, $C_{122}\to 488$, $C_{44}\to 506$): irreducible Singer cycles disperse secants uniformly and are the wrong symmetry class. Focus exclusively on **record-cap / parity-code / product-structure groups**.

2. **New Benchmarks — Relaxing $A_5 \to A_4 / D_{10} / S_3$ and 3-Parity Bridge Codes (all run via `neon/km_parity_test.py`):**
   Notice that inside $A_5 \le S_6$ (preserving Hill's design): $D_{10}$ splits the $6$-block into $1 + 5$ (`[0]` and `[1..5]`) and $S_3$ splits it into $3 + 3$ (`[0,1,2]` and `[3,4,5]`), while $S_3$ on the $4$-block fixes coordinate `3`. This permits **cross-block parity checks ("bridge codes")** linking the 4-block and 6-block!

   | Group $G = C^\perp \rtimes G_{\mathrm{perm}}$ | Space | Total orbits | Cap-orbits $M$ | Pair / Triple edges | Python ILS time | Best PG (AG) |
   |---|---|---:|---:|---:|---|---:|
   | `SplitEdel [10,2,4] + S3xA4` | $\mathrm{PG}(9,3)$ | $116$ | $62$ | $383$ / $1501$ | 1.3s | **$1216$ (`2432`)** |
   | `SplitEdel [10,2,4] + S3xD10` | $\mathrm{PG}(9,3)$ | $152$ | $104$ | $1645$ / $6486$ | 2.4s | **$1216$ (`2432`)** |
   | **`Bridge [10,3,2] + S3xD10`** *(adds $x_3 x_4=\pm 1$!)* | $\mathrm{PG}(9,3)$ | $212$ | **$149$** | $1526$ / $20360$ | 6.2s | **$1216$ (`2432`)** |
   | **`Bridge [10,3,4] + S3xS3`** *(adds $x_3 x_4 x_5 x_6=\pm 1$!)* | $\mathrm{PG}(9,3)$ | $236$ | **$134$** | $1316$ / $10977$ | 4.4s | **$1216$ (`2432`)** |
   | `PG8 Edel [9,1,6] + S3xD10` | $\mathrm{PG}(8,3)$ | $67$ | $44$ | $517$ / $201$ | 0.4s | **$528$** *(up from $512$; rec $541$!)* |
   | `PG8 Bridge [9,2,4] + S3xD10` *(adds $x_0 x_1 x_2 x_3=\pm 1$)* | $\mathrm{PG}(8,3)$ | $77$ | $53$ | $494$ / $1245$ | 0.9s | **$528$** |
   | `PG8 Edel [9,1,6] + id x D10` | $\mathrm{PG}(8,3)$ | $135$ | $119$ | $2587$ / $4841$ | 1.6s | **$528$** |

   - **Takeaway for $\mathrm{PG}(9,3)$:** `Bridge [10,3,2] + S3xD10` ($149$ vars) and `Bridge [10,3,4] + S3xS3` ($134$ vars) are the **cleanest 2-core targets**: small enough for `hg_ils` or `CaDiCaL` SAT (`>= 1217`!), strictly containing Edel's $1216$ while breaking both $A_5$ and the pure $4+6$ parity separation!
   - **Takeaway for $\mathrm{PG}(8,3)$:** Relaxing $A_5 \to D_{10}$ immediately jumped from $512 \to \mathbf{528}$ (only $14$ shy of $541$!) in $0.4$s; relaxing further to `id x C5` or `id x S3` or running `CaDiCaL` SAT on `Bridge [9,2,4] + C2xD10` ($98$ vars) is an instant cheap check for $>541$.

3. **Quantitative barrier on $L_4^*$ around Edel's $2432$ seed:** Computing the exact minimum deletion cost in $(X_1, X_2) = (H, H')$ to insert any single point $z \in \mathbb{F}_3^6 \setminus E_6$ into $X_0$ ($+16$ gain) shows the **minimum cost across all $717$ candidates is `100`** (`11` deletions in $H$ at cost $8$ + `1` in $H'$ at cost $12$, at weight-6 points $z$). Thus $(E_6, H, H')$ sits behind a barrier of height $\ge 84$ for single-point $X_0$ insertions — confirming that `PR_2` ($64$–$364$ vars) and the `Bridge [10,3,2]` / `[10,3,4]` parity-code hypergraphs ($134$–$149$ vars) are higher-leverage than local moves around $(E_6, H, H')$.
