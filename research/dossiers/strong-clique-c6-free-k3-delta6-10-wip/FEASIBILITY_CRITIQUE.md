# Adversarial Critique of STRC6/d6/FEASIBILITY.md (Closing $k = 3$ at $\Delta = 6..10$)

- **Target reviewed:** [FEASIBILITY.md](file:///workspace/research/STRC6/d6/FEASIBILITY.md) (`sha256: 0274406b3c21a186e338ae6d6e1bea46783ace11a2dc8a0d44ebd5ce2f7bb57a`, verified `OK`).
- **Scope & Rules:** Independent adversarial review (paper + bounded `/tmp/d6crit` Python checks under `ulimit -v 1200000`, `nice -n 19`; zero Lean/LRAT/`cake_lpr` builds; read-only outside `FEASIBILITY_CRITIQUE.md`, `PUSHDOWN_DESIGN.md` (+ `.sha256`), and `/tmp/d6crit/`).
- **Status:** Writing incrementally section by section.

---

## Section A — Check (1): Exactness of `d6/est.py` vs. `lemma4_bounds` Arithmetic & the `151` Count

### 1.1 Line-by-Line Comparison Against `Reduction.lean`, `Lemmas6.lean`, and `BoundsD5.lean`

We checked every constraint in [est.py](file:///workspace/research/STRC6/d6/est.py) against the Lean definitions and theorems in [Reduction.lean](file:///workspace/research/STRC6/v2_B4/l149/Reduction.lean) (`ReducedWitness`), [Lemmas6.lean](file:///workspace/research/STRC6/v2_B4/l149/Lemmas6.lean) (`lemma3_master_budget`, `lemma4_b_all_eq`, `lemma4_O_bound`, `lemma4_bounds_6_46`), and [BoundsD5.lean](file:///workspace/research/STRC6/d5_lemmas/BoundsD5.lean) (`reduced_even_of_odd_delta`, `lemma4_bounds_5_16`), corroborated by an independent exact enumerator (`/tmp/d6crit/check1.py`, `check1b.py`):

| Constraint in Lean (`ReducedWitness` + Lemmas 3–4 + `BoundsD5`) | Implemented in `est.py`? | Exact Match / Caveats |
|---|---|---|
| `2 ≤ r₀ ≤ 2 * Δ` (`hr₀_ge`, `hr₀_le_two_Δ`) | `range(2, 2*D+1)` | Exact. |
| `T ≤ Δ*(r₀ - 2) + 1` (`hT_tight`) and `T ≤ (Δ - 1)*r₀ + 1` (`hT_bound`) | Line 20 | Exact (`hT_bound` is implied by `hT_tight` + `r₀ ≤ 2Δ` + `1 ≤ Δ` via `layout_T_bound`, so checking both is harmlessly redundant). |
| `2 * T ≤ n' * Δ` (`hhandshaking`) and `r₀ ≤ n'` (`hr₀_le_n'`) | `lo = max(r0, -(-2*T//D))` | Exact integer ceiling `⌈2T/Δ⌉`. |
| `n' ≤ r₀ + (Δ - 1)*(r₀ - 2)` (`hn'_bound`) | Line 23 `min(r0+mo, r0+(D-1)*(r0-2))` | Exact. |
| `a_S + s_S + nonCliqueR0 ≤ Δ*(r₀ - 2) + 1 - T = B` (`lemma3_master_budget`) | `a in range(B+1)` | Exact for `a_S` maximizing `|O|`; setting `s_S = nonCliqueR0 = 0` is optimal because `b_all` is maximized when `s_S = 0`. |
| `b_all + 2*a_S + s_S + k11 = (Δ - 1)*(r₀ - 2)` (`lemma4_b_all_eq`) | `b = (D-1)*(r0-2) - 2*a`, skip if `b < 0` | Exact: `s_S = 0, k11 = 0` is always feasible in `lemma4_bounds` arithmetic (for `2 ≤ r₀ ≤ 2Δ`, `k11 = 0` is also graph-feasible since `r₀ - 2 ≤ 2(Δ - 1)`), and maximizing `b` maximizes `⌊b/k⌋`. |
| `lemma4_O_bound` (`3 ≤ Δ`, `O ≠ ∅` $\implies \exists x, k \ge 1,\; k|O| \le b_{\text{all}},\; x \le \min(\Delta-2, a_S),\; |O| \le (\Delta+1)+(\Delta-3)(x+k)$) | `x = min(D-2, a)`, `k in range(1, b+2)`, `min(b//k, D+1+(D-3)*(x+k))` | Exact for all `Δ ≥ 3`! Because `Δ - 3 ≥ 0`, `x = min(Δ - 2, a)` is strictly optimal. Also `O = ∅` (`|O| = 0`) is never wrongly dropped because `a = 0` gives `b = (Δ-1)(r₀-2) ≥ 0` and `k = 1` gives `best ≥ 0`. |
| `Odd Δ ∧ r₀ = 2Δ → Even n'` (`reduced_even_of_odd_delta`) | Line 25 | Exact. |

### 1.2 Verification of `151` at $\Delta = 6, T = 21$ (and Cross-Checks for $\Delta = 4..10$)

Independent enumeration confirms **100% agreement** with `est.py` across every tested pair:
- $\Delta = 4, T = 12$: **34** cells (reproduces `casesD4`).
- $\Delta = 5, T = 16$: **72** cells (reproduces `casesD5` in [BoundsD5.lean](file:///workspace/research/STRC6/d5_lemmas/BoundsD5.lean#L61-L68) with `maxND5 = 13, 18, 21, 22, 23, 24`).
- $\Delta = 6, T = 46$: **51** cells with `r₀ ∈ {10, 11, 12}` and `n' ∈ 16..29, 16..33, 16..34` (reproduces `lemma4_bounds_6_46` in [Lemmas6.lean](file:///workspace/research/STRC6/v2_B4/l149/Lemmas6.lean#L907-L911)).
- **$\Delta = 6, T = 21$: `151` IS EXACT** for `lemma4_bounds` arithmetic:
  - `r0 = 6` (`B = 4`, `b + 2a ≤ 20`): `n = 7..22` (`16` cells; `max|O| = 16` at `(a, b, x, k) = (2, 16, 2, 1)`).
  - `r0 = 7` (`B = 10`, `b + 2a ≤ 25`): `n = 7..26` (`20` cells; `max|O| = 19` at `(3, 19, 3, 1)`).
  - `r0 = 8` (`B = 16`, `b + 2a ≤ 30`): `n = 8..30` (`23` cells; `max|O| = 22` at `(4, 22, 4, 1)`).
  - `r0 = 9` (`B = 22`, `b + 2a ≤ 35`): `n = 9..31` (`23` cells; `max|O| = 22` at `(4, 27, 4, 1)`).
  - `r0 = 10` (`B = 28`, `b + 2a ≤ 40`): `n = 10..32` (`23` cells; `max|O| = 22` at `(4, 32, 4, 1)`).
  - `r0 = 11` (`B = 34`, `b + 2a ≤ 45`): `n = 11..33` (`23` cells; `max|O| = 22` at `(4, 37, 4, 1)`).
  - `r0 = 12` (`B = 40`, `b + 2a ≤ 50`): `n = 12..34` (`23` cells; `max|O| = 22` at `(3, 44, 3, 2)` — note `k = 2` ties `k = 1` here, both giving `22`, and $\Delta = 6$ is even so there is no parity cut).
  - Total: `16 + 20 + 5 × 23 = 151`.
- $\Delta = 7..10$ (`T = 26, 31, 36, 41`): `254, 442, 639, 958` cells, matching [est_cellcounts.out](file:///workspace/research/STRC6/d6/est_cellcounts.out).

### 1.3 Subtle Missing Graph-Level Constraints (Not in `lemma4_bounds`, Minor Impact)

While `est.py` matches `lemma4_bounds` arithmetic exactly, two minor discrepancies between the arithmetic relaxation and actual `ReducedWitness` graphs should be noted:
1. **Unenforced graph-size bounds inside `lemma4_O_bound` (`a_S ≤ C(r₀-2, 2)`, `x ≤ r₀ - 3`, `k ≤ min(Δ, r₀ - 2)`):** None of these are in `est.py` (nor in `BoundsD5.lean`), yet testing all three in `/tmp/d6crit/check1.py` changes **0 cells** across $\Delta = 4..10$ because the maximizing `(a, x, k)` already satisfies them. (Also, `est.py` implicitly assumes `Δ ≥ 3`; for `Δ < 3`, `(D - 3)` turns negative whereas Lean's `ℕ` subtraction saturates at `0`.)
2. **Simple-graph edge-count lower bound `T ≤ C(n, 2) - 2(n - r₀)` (and degree-sum cap using `deg(0)+deg(1) ≤ 2(r₀-1)`, `deg(o) ≤ n - 3`):** Neither `BoundsD5.lean` nor `est.py` enforces this, because `ReducedWitness` only stores `2T ≤ nΔ` (`hhandshaking`). For `n ≤ Δ`, handshaking is weaker than `|E(K_n)| = n(n-1)/2` minus the `2(n - r₀)` non-edges between `{0, 1}` and `O`. This leaves trivially dead small-`n` cells in the table:
   - $\Delta = 6, T = 21$: **`(7, 6)`** (`max |E| = C(7,2) - 2 = 19 < 21`, explaining why [probe.out](file:///workspace/research/STRC6/d6/probe.out#L4) refuted `(7, 6)` in `1` iter / `0` cuts / `0.00 s`!).
   - $\Delta = 7..10$: `1, 4, 6, 6` trivially dead cells (e.g. `(8, 8)` at $\Delta = 8, T = 31$ has `C(8,2) = 28 < 31`; `(9, 9)` at $\Delta = 10, T = 41$ has `C(9,2) = 36 < 41`).
   - This is not a bug in `est.py` relative to `lemma4_bounds`, since `BoundsD5.lean` also included the trivially dead `(7, 5)` (`max |E| = 15 < 16`), so **151 is right** as the exact `lemma4_bounds` count (with `150` non-trivially edge-feasible cells at $\Delta = 6$).

---

## Section B — Check (2): Audit of Scaling Numbers, Probes, and Extrapolations

### 2.1 Verified Exact Figures vs. Under-/Over-Statements

All raw table numbers in `FEASIBILITY.md` §1 (from `RESULT_D5_v2.md` / `BATCH_REPORT.md`), §2 (`est_D6_T21.out`), and §6 (`est_cellcounts.out`, `max n = 46, 60, 76, 94`, max base CNFs up to `170,903 / 1,608,592`) check out digit-for-digit (`/tmp/d6crit/check1b.py`, `check2_scaling.py`). However, the **interpretations and extrapolations** contain **five concrete errors / distortions** (three understatements, two overstatements):

1. **UNDERSTATED — Real Leaf CNF Sizes (`§2`, lines 30–31, 44):**
   - `FEASIBILITY.md` cites `base_cnf` (`cegar_d4.cnf_gen`) scaling of `~2.4×` vs. $\Delta = 5$'s base max (`15,431 / 6,563 = 2.35×` vars, actually **`2.93×`** clauses: `73,658 / 25,102`) and writes *"real leaf CNFs will be larger (Delta=5: up to ~1.4–2x base after cuts/T2a)"*.
   - **Why this fails at $\Delta = 6$:** In [CNFC6_D5.lean](file:///workspace/research/STRC6/d5_batch/CNFC6_D5.lean), real split leaves add `lightBaseCNF` (`n` sequential `atLeastSeq(..., d_min)` counters), `b1ZeroClauses` (at `r₀ = 2Δ`), and cubic **`T2a`** anchor cuts scaling as $\Theta(|S|^2 |O|^3)$. Exact counts (`/tmp/d6crit/check2_scaling.py`):
     - `(26, 7)` unsplit: base `22,772` clauses $\to$ `32,012` (`+T1`) $\to$ **`148,292`** (`+T1+T2a`, **`6.5×` base**).
     - `(30, 8)(0,5,1)`: base `10,701 / 35,263` $\to$ `light` `12,265` vars / `41,111` (`not2a`) $\to$ **`133,511`** (`+T2a`; up to `236k` on balanced profiles — **`6.9×`** $\Delta = 5$'s max `34,504`!).
     - `(34, 12)(0,5,5)`: base `15,431 / 73,658` $\to$ `r10Light` **`21,635` vars / `122,560` clauses (`not2a`) / `307,360` clauses (`+T2a`, `4.2×` base, `8.9×` $\Delta = 5$'s max!)**.
   - Also, comparing pre-`(e1)` max `(34, 12)` to pre-`(e1)` `(24, 10)` hides an asymmetry: at $\Delta = 5$, `(e1)` cut peak `n` down to `21` (`max vars = 5,395`), whereas at $\Delta = 6$, `(e1)` only starts at `r₀ = Δ + 3 = 9` and **does not touch `r₀ = 8` (`n ≤ 30`, `12,265` vars)**, so `not2a` is **mandatory** for large `n` (never mentioned in `FEASIBILITY.md`).

2. **OVERSTATED (Apples-to-Oranges) — The `(16, 8)` `3,300` Raw Cuts Comparison (`§3`, lines 60–63):**
   - `FEASIBILITY.md` highlights `(16, 8)` unsplit taking `67` iters / `3,300` raw cuts / `10.2 s` and contrasts `3,300` with the *entire* $\Delta = 5$ `r₀ = 8` band (`900` over `52` leaves, claiming `~3.7×`).
   - **Defect:** $\Delta = 5$'s `r₀ = 8` band used **profile-split `lightBaseCNF` (`d_min = r₀ - Δ`) + upfront `T1 + T2a + T2b` anchor cuts**, whereas `probe.py` ran **unsplit `cnf_gen` with zero `d_min` and zero upfront cuts**. Re-running `(16, 8)` under the actual `CNFC6_D5` `light + T1 + T2a + T2b` encoding (`/tmp/d6crit/check2_probe168.py`) drops cuts by **33×–66×** and wall time by **7×–50×**:
     - `(16, 8)(0,5,1)`: `UNSAT` in `3` iters / `100` cuts / `1.52 s`;
     - `(16, 8)(0,3,3)`: `UNSAT` in `2` iters / `50` cuts / `0.20 s`;
     - `(16, 8)(2,2,2)`: `UNSAT` in `2` iters / `50` cuts / `0.20 s`.
   - The mid band `r₀ = 8, 9` (and `r₀ = 10` if `(e2)` fails!) IS still the true crux, but the `probe.py` `(16, 8)` number dramatically overstates cut explosion while leaving the actual hard regime (`n = 18..24` at `r₀ = 8, 9`, `d_min = 2, 3`) untested.

3. **FLAWED CONTROL — `(15, 9)` $T = 20$ SAT Control Is Not a Valid `ReducedWitness` (`§3`, lines 53, 61–62):**
   - `FEASIBILITY.md` claims `(15, 9) D6 T20` SAT is *"consistent with the hairy K5 at r0 = 9"*.
   - **False for `ReducedWitness`:** In hairy $K_5$ at $\Delta = 6$ ($n = 15$, core $K_5$ of deg $6$, $10$ pendant leaves of deg $1$), a core edge has $|N[u] \cup N[v]| = 9$, but a **pendant edge** has $|N[u] \cup N[v]| = \mathbf{7}$! Since `ReducedWitness.hmin_nbhd` minimizes $|N[u] \cup N[v]|$ over all clique edges, hairy $K_5$ lives at **`r₀ = 7`** (`d_min = 1`), **not** `r₀ = 9` (and also **not** `r₀ = 6`, correcting `NEXT_STRC6.md` §B.3 line 145: `(15, 6) T=20` is actually **UNSAT**!).
   - Checking in `/tmp/d6crit/check2_scaling.py` & `check2_probe168.py`: `(15, 9)` only returned SAT in `probe.py` because `cnf_gen` omits `d_min = r₀ - Δ = 3` (the decoded model had `|E| = 21, |C| = 20`, degree sequence `1^8 2^2 6^5`, actual `min r₀ = 7`); adding `d_min = 3` (as in `lightBaseCNF`) immediately makes `(15, 9) T=20` **UNSAT**! Meanwhile `(15, 7) T=20` cleanly recovers exact hairy $K_5$ (`|E| = |C| = 20`, `1^10 6^5`, `min r₀ = 7`).

4. **OVERSTATED / MISDIAGNOSED — Lean Emitter & Soundness RSS (`§4` item 2, lines 70–72):**
   - `FEASIBILITY.md` warns that `EmitC6_D5` (`1.90 GB`) and `SoundnessC6_D5` (`1.92 GB`) will blow memory with `~2–3×` the clauses/cuts.
   - **Misread baseline:** Per [BATCH_REPORT.md](file:///workspace/research/STRC6/d5_batch/BATCH_REPORT.md#L37-L54), emitting **one** single leaf (`P0.4`) already used **`1900.04 MB`**, while streaming **all 180 leaves** (`EmitC6_D5`) used **`1904.11 MB`** (only **`+4.1 MB`** delta!), and [EmitC6_D5.lean](file:///workspace/research/STRC6/d5_batch/EmitC6_D5.lean#L45-L58) already streams per-band (`D5_EMIT_GROUP`) one leaf at a time. The `~1.9 GB` is the fixed Lean 4 + Mathlib import footprint. Real Lean memory risk at $\Delta = 6$ lies only in elaborating huge literal `CutsD6_*.lean` files (easily sharded by `(r0, n)` or avoided via symbolic upfront cuts), NOT in streaming emission or `SoundnessC6`.

5. **DIRECTIONALLY SOUND (POTENTIALLY UNDERSTATED ON TAIL) — `cake_lpr` RSS, Disk, CPU, and Band Analogy (`§4`, `§7`):**
   - **Leaf count check:** `36 + 23*(9+6+4+2+1) = 36 + 506 = 542` pre-`(e1)` leaves is right (minor typo `= 506 = 542` on line 45; unsplit lowest two bands `r₀ = Δ, Δ+1` matches $\Delta = 5$). Post generic `(e1)` is `440`; post claimed `(e1)+(e2)` is `371`. Even `r₀ = 8` alone (`207` leaves) exceeds the entire $\Delta = 5$ batch (`180` leaves).
   - **Crucial `d_min` band-shift risk (missed by `FEASIBILITY.md`):** At $\Delta = 5$, `r₀ = 8` (`d_min = 3`) generated `49%` of total LRAT (`39.0 MB`), and `r₀ = 9` (`d_min = 4`) hit the **`936 MB` `cake_lpr` RSS cliff** at `(16, 9)` (jumping `6.3×` per vertex: `0.36 → 2.46 → 15.52 MB` LRAT from `n = 14 → 15 → 16`!). At $\Delta = 6$, the `d_min` bands shift up by `+1`:
     - `r₀ = 8` (`d_min = 2`, `n ≤ 30`, `207` leaves) corresponds to $\Delta = 5$'s `r₀ = 7`;
     - `r₀ = 9` (`d_min = 3`, `n ≤ 26` post-`(e1)`, `108` leaves) corresponds to $\Delta = 5$'s `r₀ = 8`;
     - `r₀ = 10` (`d_min = 4`, `n ≤ 23` post-`(e1)` / `≤ 12` if `(e2)` holds) corresponds to $\Delta = 5$'s `r₀ = 9`!
   - Thus `FEASIBILITY.md`'s inherited `2–6+ GB` `cake_lpr` RSS, `300–1,500 MB` `.lrat.xz` (`0.8–5+ GiB` raw LRAT on `/tmp`), and `10–60+ CPU-hr` warnings are **sound as a major-risk flag — and could be SEVERELY UNDERSTATED** unless `(e2)` is actually proved (and even with `(e2)`, `r₀ = 9` at `n = 16..24` remains unprobed!). Meanwhile §6's conclusion that $\Delta = 7..10$ is infeasible via blind `ReducedWitness` SAT is **completely sound** (and stronger once real leaf clause blowup is included).

---

## Section C — Check (3): Verification of `(e1)` and `(e2)` Lemma Claims at $\Delta = 6$ (with Complete Proofs + New `r₀ = 9` Strengthening)

### 3.1 Status of `(e1)` (`no_P3_in_O_of_c6Free` and `151 → 112` Cells): **PROVED & VERIFIED**

1. **General lemma already formalized in Lean:** In [OPathFreeD5.lean](file:///workspace/research/STRC6/d5_lemmas/OPathFreeD5.lean#L619-L761), `no_P3_in_O_of_c6Free` and `c6free_deg_O_le_one` are **already proved for arbitrary `Δ, T`** whenever `Δ + 3 ≤ w.r₀` (no $\Delta = 5$ specialization). Thus at $\Delta = 6$, for all $r_0 \in \{9, 10, 11, 12\}$, every $o \in O$ has $\deg_O(o) \le 1$, hence $\deg_S(o) = \deg(o) - \deg_O(o) \ge (r_0 - 6) - 1 = r_0 - 7$.
2. **$E(G'[O]) = \emptyset$ at $r_0 = 12$ ($r_0 = 2\Delta$):** The proof in `OPathFreeD5.lean:1228–1286` generalizes verbatim to every $\Delta$: if $o_1 o_2 \in E(G'[O])$, then $\deg_O = 1$ and $\Delta$-regularity give $\deg_S(o_1) = \deg_S(o_2) = \Delta - 1 = 5$; by Lemma E1 (`c6free_O_edge_dichotomy`), $(N(o_1) \cup N(o_2)) \cap S$ lies inside $S_{10}$ or $S_{01}$ (each of size $\Delta - 1 = 5$), forcing $N(o_1) \cap S = N(o_2) \cap S$; then any clique edge $s_1 o_1 \in C'$ has common neighbor $o_2$, contradicting `reduced_regular_at_two_delta` (`|N(s_1) ∩ N(o_1)| = 0`).
3. **Exact post-`(e1)` counts (`151 → 112`):** From `b_all ≤ (Δ - 1)(r₀ - 2) = 5(r₀ - 2)` and $\sum_{o \in O} \deg_S(o) = b_{\text{all}}$:
   - $r_0 = 9$: $2|O| \le 35 \implies |O| \le 17$ ($n \le 26$, `18` cells, `-5`).
   - $r_0 = 10$: $3|O| \le 40 \implies |O| \le 13$ ($n \le 23$, `14` cells, `-9`).
   - $r_0 = 11$: $4|O| \le 45 \implies |O| \le 11$ ($n \le 22$, `12` cells, `-11`).
   - $r_0 = 12$: $6|O| \le 50 \implies |O| \le 8$ ($n \le 20$, `9` cells, `-14`).
   - Total: `16 + 20 + 23 + 18 + 14 + 12 + 9 = 112` cells (`440` leaves with `r₀ = 6, 7` unsplit). **Verified.**

### 3.2 Status of `(e2)` (`|O| ≤ 2` at `r₀ = 10, 11`; `|O| ≤ 1` at `r₀ = 12`): **TRUE — COMPLETE PEN-AND-PAPER PROOF**

`FEASIBILITY.md` flagged `(e2)` as unverified (and `NEXT_STRC6.md` only checked it heuristically via Probe B2). We prove all three claims cleanly on paper (and cross-checked exhaustively in `/tmp/d6crit/check3_e2.py`), using two elementary 4-line $C_6$ obstructions valid for **every** $C_6$-free `ReducedWitness`:

- **Lemma (e2-i) [General-Bridge `T2m`]:** Fix an anchor $z \in \{0, 1\}$ with $A_z := N(z) \cap S$, and let $o_1, o_2 \in O$ be distinct. Suppose $c \in N(o_1) \cap N(o_2) \cap S$ (any common neighbor in $S$, not necessarily in $A_z$). Then there CANNOT exist distinct $a \in (N(o_1) \cap A_z) \setminus \{c\}$ and $b \in (N(o_2) \cap A_z) \setminus \{c\}$ (otherwise $z - a - o_1 - c - o_2 - b - z$ is a simple $C_6$). In particular:
  - if $c \notin A_z$, then either $N(o_1) \cap A_z = \emptyset$, or $N(o_2) \cap A_z = \emptyset$, or $N(o_1) \cap A_z = N(o_2) \cap A_z = \{a\}$ (singleton);
  - if $c \in A_z$, then either $|N(o_1) \cap A_z| = 1$, or $|N(o_2) \cap A_z| = 1$, or $N(o_1) \cap A_z = N(o_2) \cap A_z = \{c, a\}$ (size $2$).
- **Lemma (e2-ii) [$S_{11}$-Bridge]:** If $s^* \in S_{11}$, no $o \in O$ can have distinct neighbors $a \in A_0 \setminus \{s^*\}$ and $b \in A_1 \setminus \{s^*\}$ (else $0 - s^* - 1 - b - o - a - 0$ is a $C_6$). Consequently:
  - if $k_{11} = 1$ ($S_{11} = \{s^*\}$), every $o \in O$ satisfies $N(o) \cap S \subseteq A_0$ or $N(o) \cap S \subseteq A_1$;
  - if $k_{11} \ge 2$, every $o \in O$ satisfies $N(o) \cap S \subseteq S_{10}$, or $\subseteq S_{01}$, or $\subseteq S_{11}$ with $|N(o) \cap S_{11}| \le 2$ (three distinct $s_1, s_2, s_3 \in N(o) \cap S_{11}$ give $0 - s_1 - o - s_2 - 1 - s_3 - 0$).

**Step 1 ($E(G'[O]) = \emptyset$ for $r_0 \in \{10, 11, 12\}$ at $\Delta = 6$):**
Suppose $o_1 o_2 \in E(G'[O])$. By `(e1)`, $\deg_O(o_1) = \deg_O(o_2) = 1$, so $\deg_S(o_i) \ge (r_0 - 6) - 1 \ge 3$. By Lemma E1, $(N(o_1) \cup N(o_2)) \cap S$ lies inside a single side $A \in \{S_{10}, S_{01}\}$ (not a singleton in $S_{11}$, as $\deg_S \ge 3$). Since $|A| \le \Delta - 1 = 5$, pigeonhole gives $|N(o_1) \cap N(o_2) \cap A| \ge 3 + 3 - 5 = 1$, while $|N(o_1) \cap A| \ge 3$ and $|N(o_2) \cap A| \ge 3$, directly contradicting Lemma (e2-i) at $z \in \{0, 1\}$ with $A \subseteq A_z$! *(Notice this kills $E(G'[O])$ uniformly for ALL $r_0 \in \{10, 11, 12\}$ without even needing the defect inequality!)* Hence $\deg_S(o) = \deg(o) \ge r_0 - 6$ for every $o \in O$.

**Step 2 (`|O| ≤ 1` at $r_0 = 12$):**
Here $k_{11} = 0$, $|S_{10}| = |S_{01}| = 5$, and every $o \in O$ has $\deg_S(o) = 6$, hence hits BOTH $S_{10}$ and $S_{01}$ ($\ge 1$ neighbor on each side). If distinct $o_1, o_2 \in O$ exist, $6 + 6 = 12 > 10 = |S|$ yields a common neighbor $c \in N(o_1) \cap N(o_2) \cap S$; WLOG $c \in S_{10}$ ($c \notin S_{01}$). Lemma (e2-i) at $z = 1$ forces $N(o_1) \cap S_{01} = N(o_2) \cap S_{01} = \{y\}$ (size $1$), hence $|N(o_1) \cap S_{10}| = |N(o_2) \cap S_{10}| = 5$, contradicting Lemma (e2-i) at $z = 0$. $\square$

**Step 3 (`|O| ≤ 2` at $r_0 \in \{10, 11\}$, and `|O| = 0` for `(2, 3, 3)` at $r_0 = 10$):**
Here every $o \in O$ has $\deg_S(o) \ge 4$ and $|S| \le 9$.
- *Case $k_{11} \ge 2$ (`(2, 3, 3)` at $r_0 = 10$):* By (e2-ii), $\deg_S(o) \le \max(|S_{10}|, |S_{01}|, 2) = 3 < 4$, so **`|O| = 0`**.
- *Case $k_{11} = 1$ (`(1, 4, 4)` at $r_0 = 11$, `(1, 4, 3)` at $r_0 = 10$):* By (e2-ii), every $o \in O$ has $N(o) \cap S \subseteq A_0$ or $\subseteq A_1$ (each $|A_z| \le 5$). Two vertices in the same $A_z$ have $4 + 4 = 8 > 5 \ge |A_z|$, contradicting (e2-i) on $z$. Thus at most one vertex per side, giving **`|O| ≤ 2`**.
- *Case $k_{11} = 0$ (`(0, 5, 4)` at $r_0 = 11$; `(0, 5, 3)`, `(0, 4, 4)` at $r_0 = 10$):* Here $|S_{10}| \le 5$, $|S_{01}| \le 4$. Call $o \in O$ *pure-0* if $N(o) \cap S_{01} = \emptyset$, *pure-1* if $N(o) \cap S_{10} = \emptyset$, and *mixed* otherwise.
  1. *At most one pure-0 and at most one pure-1:* Two pure-0 vertices have $\ge 4$ neighbors each in $S_{10}$ ($|S_{10}| \le 5$), violating (e2-i) on $z = 0$; symmetrically for pure-1 on $S_{01}$ ($|S_{01}| \le 4$).
  2. *Every two mixed vertices are disjoint in $S$:* If mixed $o_1, o_2$ share $c \in S_{10}$, (e2-i) on $z = 1$ forces $N(o_1) \cap S_{01} = N(o_2) \cap S_{01} = \{y\}$ (size $1$), whence $|N(o_1) \cap S_{10}| \ge 3$ and $|N(o_2) \cap S_{10}| \ge 3$, contradicting (e2-i) on $z = 0$! Symmetrically if $c \in S_{01}$.
  3. *No $|O| \ge 3$:*
     - If a pure-0 vertex $o_0$ exists ($|N(o_0) \cap S_{10}| \ge 4$), then for every $o \in O \setminus \{o_0\}$, either $N(o) \cap N(o_0) = \emptyset$ (leaving $\le 5 - 4 = 1$ vertex in $S_{10}$) or they share $c \in S_{10}$ (forcing $|N(o) \cap S_{10}| = 1$ by (e2-i) on $z = 0$); in either case $|N(o) \cap S_{01}| \ge 4 - 1 = 3$. If two such vertices $o_2, o_3 \in O \setminus \{o_0\}$ existed, then $3 + 3 = 6 > 4 \ge |S_{01}|$ contradicts (e2-i) on $z = 1$!
     - Symmetrically, if a pure-1 vertex $o_1$ exists and $|O| \ge 3$, the other two vertices each have $\ge 3$ neighbors in $S_{10}$ ($3 + 3 = 6 > 5 \ge |S_{10}|$), contradicting (e2-i) on $z = 0$!
     - Otherwise all $\ge 3$ vertices are mixed, hence pairwise disjoint in $S$, requiring $|S| \ge 3 \cdot 4 = 12 > 9 \ge |S|$, contradiction! $\square$

### 3.3 NEW DISCOVERY — `(e2)` Extends to `r₀ = 9` and Collapses It from `108` Leaves (`n ≤ 26`) to `21` Leaves (`n ≤ 14`)!

Neither `FEASIBILITY.md` nor `NEXT_STRC6.md` realized that the exact same `(e1) + (e2-i) + (e2-ii)` toolkit **also slashes `r₀ = 9`** (which `FEASIBILITY.md` feared as a peak-RSS band with `n ≤ 26`, `108` leaves!). Proof (exhaustively confirmed across all 6 profiles in `/tmp/d6crit/check3_e2_full.py`):
- **At `r₀ = 9` ($\Delta = 6, d_{\min} = 3$, defect $\le 3$):** By `(e1)`, $O = O_{\text{iso}} \sqcup O_{\text{match}}$ where $\deg_S(o) \ge 3$ on $O_{\text{iso}}$ and $\deg_S(o) \ge 2$ on $O_{\text{match}}$.
  1. **Every matched pair $o_1 o_2 \in E(G'[O])$ has disjoint $S$-neighborhoods inside one side ($|S_{10}| \ge 4$), and $|O_{\text{match}}| \le 2$ (at most ONE edge in $G'[O]$!):**
     By Lemma E1, $(N(o_1) \cup N(o_2)) \cap S \subseteq A \in \{S_{10}, S_{01}\}$ (size $\ge 2$ rules out $S_{11}$ singleton). By (e2-i), $N(o_1) \cap N(o_2) \cap A$ is either empty or equals $N(o_1) \cap A = N(o_2) \cap A$ of size $2$. The latter forces $\deg(o_1) = 3$ (slack $3$) while $o_2$ is a common neighbor of $o_1$ and its clique neighbor $s_1 \in N(o_1) \cap A$, giving defect $\ge 3 + 1 = 4 > 3$, contradiction! Thus $N(o_1) \cap S$ and $N(o_2) \cap S$ are **disjoint** of size $\ge 2$ inside $A$ (forcing $|A| \ge 4$, so $O_{\text{match}} = \emptyset$ for `(1,3,3)`, `(2,3,2)`, `(3,2,2)`!). If a second matched edge $o_3 o_4$ existed, it must also lie in $S_{10}$ ($|S_{10}| \le 5$). Since $|S_{10} \setminus (N(o_1) \cup N(o_2))| \le 1$, both $N(o_3)$ and $N(o_4)$ hit $N(o_1) \cup N(o_2)$; they cannot both miss $N(o_2)$ (since $|S_{10} \setminus N(o_2)| \le 3 < 4 \le |N(o_3) \cup N(o_4)|$) nor both miss $N(o_1)$, so WLOG $\exists x \in N(o_1) \cap N(o_3)$ and $\exists y \in N(o_2) \cap N(o_4)$, creating $C_6 = x - o_1 - o_2 - y - o_4 - o_3 - x$, contradiction!
  2. **`|O_iso| ≤ 3` (and profile-by-profile `max |O| = (5, 4, 3, 2, 1, 0)`):**
     - For $k_{11} \ge 1$, (e2-ii) + (e2-i) immediately give $|O_{\text{iso}}| \le 2$ (`(1,3,3)` and `(1,4,2)`), $\le 1$ (`(2,3,2)`), and $= 0$ (`(3,2,2)`).
     - For $k_{11} = 0$, every two *mixed* vertices $o_1, o_2 \in O_{\text{iso}}$ are STILL **pairwise disjoint in $S$**: if they shared $c \in S_{10}$, (e2-i) on $z = 1$ forces $N(o_1) \cap S_{01} = N(o_2) \cap S_{01} = \{y\}$, so $|N(o_i) \cap S_{10}| \ge 2$, and then (e2-i) on $z = 0$ with common neighbor $y \notin S_{10}$ gives $0 - a_1 - o_1 - y - o_2 - a_2 - 0$ ($C_6$)! Hence at most $\lfloor 7 / 3 \rfloor = 2$ mixed vertices exist, and at most one pure-0 and one pure-1 exist (cannot all four coexist since pure-0 + pure-1 overlap with mixed violates (e2-i)), yielding $|O_{\text{iso}}| \le 3$ and therefore **`|O| ≤ 3 + 2 = 5` (`n ≤ 14`)**!
  - **Net impact on $\Delta = 6$ `ReducedWitness` table:**
    - `r₀ = 9`: drops from `18` cells / `108` leaves (`n ≤ 26`) to **`6` cells / `21` leaves (`n ≤ 14`)**: `max|O| = 5` on `(0,4,3)`, `4` on `(0,5,2)`, `3` on `(1,4,2)`, `2` on `(1,3,3)`, `1` on `(2,3,2)`, `0` on `(3,2,2)`.
    - `r₀ = 10..12`: `3 + 3 + 2 = 8` cells / **`18` leaves** (`n ≤ 13`; `(2,3,3)` at `r₀ = 10` has `|O| = 0`).
    - **Every cell with `r₀ ≥ 9` now has `n ≤ 14` (`39` tiny leaves total, down from `197`!)**, leaving **`r₀ = 8` (`23` cells, `207` leaves, `n ≤ 30`)** as the ONLY large `ReducedWitness` band (because `r₀ = 8 < Δ + 3 = 9` does NOT enjoy `(e1)` `no_P3_in_O`)!
    - *(Note: all proofs above are pen-and-paper + Python verified, still **`unverified in Lean`** until formalized.)*

---

## Section D — Check (5): Pushdown Design for Extending `ld3/PROOF_1A.md` ($\Delta \ge 11$) to $\Delta = 10, 9, 8, 7$

*(Also published standalone as [PUSHDOWN_DESIGN.md](file:///workspace/research/STRC6/d6/PUSHDOWN_DESIGN.md) with checksum [PUSHDOWN_DESIGN.md.sha256](file:///workspace/research/STRC6/d6/PUSHDOWN_DESIGN.md.sha256). Status: pen-and-paper + bounded Python blueprint, **NOT Lean-verified yet**.)*

### D.1 Section-by-Section Audit of `ld3/PROOF_1A.md`: Exactly Where $\Delta \ge 11$ Is Used

Going line-by-line through all 8 sections of [PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md):

| `PROOF_1A` Section | Lemma / Theorem | Exact Inequality Using $\Delta$ | Sharpest $\Delta$ Where Current Text Already Works | First $\Delta$ That Fails |
|---|---|---|---|---|
| **§1** (Setup & Sharpness) | `H_{3,Δ}`, $|S| \ge 5\Delta - 9 > 0$ | $\Delta \ge 5$ (sharpness), $\Delta \ge 2$ ($S \neq \emptyset$) | **$\Delta \ge 5$** | — |
| **§2** (Step 1) | Lemma 2.1 ($\mu(H) \le 5$, `CCKP43`) | None ($\Delta$-independent) | **All $\Delta \ge 1$** | — |
| **§3** (Step 2) | Theorem 3.3 & Cor. 3.4 (Tutte–Berge) | None ($\Delta$-independent) | **All $\Delta \ge 1$** | — |
| **§4** (Common Tools) | Lemmas 4.1 (`K33`), 4.2 (`P3_weak`), 4.3 (Step 5 on $I_0$), Prop. 4.4 | None ($\Delta$-independent) | **All $\Delta \ge 1$** | — |
| **§5** (`|U| = 0`, $d = 5$) | Thm. 5.5 line 300: $h(5) = 36 \le 5\Delta - 10$ | $46 \le 5\Delta$ | **$\Delta \ge 10$** | **$\Delta = 9$** ($36 > 35$) |
| **§5** (`|U| = 1`, $d = 4$) | Thm. 5.5 line 301: $\Delta + 26 \le 5\Delta - 10$ | $36 \le 4\Delta$ | **$\Delta \ge 9$** | **$\Delta = 8$** ($26 > 22$) |
| **§5** (`|U| = 2`, $d = 3$) | Thm. 5.5 line 302: $2\Delta + 17 \le 5\Delta - 10$ | $27 \le 3\Delta$ | **$\Delta \ge 9$** | **$\Delta = 8$** ($17 > 14$) |
| **§5** (`|U| = 3`, $d = 2$) | Thm. 5.5 line 303: $3\Delta + 10 \le 5\Delta - 10$ | $20 \le 2\Delta$ | **$\Delta \ge 10$** | **$\Delta = 9$** ($10 > 8$) |
| **§6.1** (`|U| = 4, C_0 = ∅`) | Line 318: $4\Delta \le 5\Delta - 10$ | $10 \le \Delta$ | **$\Delta \ge 10$** | **$\Delta = 9$** ($36 > 35$) |
| **§6.2** (`|U| = 4, C_0 ≠ ∅`) | Lem. 6.1(3) line 355: budget $\le 12 - \Delta \le 1$ | $\Delta \ge 11$ (forces $|E(G[U])| + e \le 1$) | **$\Delta \ge 11$** | **$\Delta = 10$** (budget $\le 2$ if $|E(C_0)| = 3$) |
| **§6.2** (`|U| = 4` Subcase 4.1A) | Thm. 6.3 line 374: $\Delta - 5 \ge 3$ ($K_{3,3}$) | $\Delta \ge 8$ | **$\Delta \ge 8$** | $\Delta = 7$ |
| **§6.2** (`|U| = 4` Subcase 4.1B) | Thm. 6.3 line 380: $\Delta - 7 \ge 3$ ($K_{3,3}$) | $\Delta \ge 10$ | **$\Delta \ge 10$** | $\Delta = 9$ |
| **§7.2** (`|U| = 5`, Case 7A) | Lem. 7.2 line 425: $\Delta - 5 \ge 1$ | $\Delta \ge 6$ | **$\Delta \ge 6$** | $\Delta = 5$ |
| **§7.3** (`|U| = 5`, Lem. 7.3) | Lem. 7.3 line 444: $M_a + M_b + 3 \le \Delta + d_c$, $\Delta \ge 7$ | $\Delta \ge \max(7,\; M_a + M_b - d_c + 3)$ | **$\Delta \ge 7$** (lemma itself) | — |
| **§7.3** (`|U| = 5`, Thm. 7.5) | Line 476 & line 500: proves $M_a + M_b \le d_c + 8$ (actual max is $d_c + 7$!) | $d_c + 8 + 3 \le d_c + \Delta \iff \Delta \ge 11$ | **$\Delta \ge 11$** (only line 500 loses $+1$!) | **$\Delta = 10$** (fixed in 2 lines!) |

### D.2 Strengthened Lemmas Needed Per $\Delta \in \{10, 9, 8, 7\}$ (Proofs & Exact Residuals)

#### Tier 1 — $\Delta = 10$ ($T = 41$, target $\omega'_2 \le 40$): **100% SAT-FREE (~180 LOC over `PROOF_1A`)**
1. **Lemma P10-A (`|U| = 5`, 2-line fix to `PROOF_1A` Theorem 7.5 line 500 $\implies \Delta \ge 10$):** Keep $+|E_{\text{in}}|$ in Lemma 7.4 line 460 (`f(a) + f(b) + e_c + |E_in| ≤ 8`). At line 500 ($\bar{d}_c = 2, f(a) < f(c) \le f(b)$): if $f(a) \ge 1$, $M_a + M_b = 2 + e_c + f(b) \le 2 + (8 - f(a)) \le 9 = d_c + 7$; if $f(a) = 0$, then $d_a = e_a = 0 \implies a \in B$ (so $e_c \le e_a = 0$) and $ab \notin E(G)$ (so $|E_{\text{in}}| = 1$), forcing $f(b) \le 7$ and $M_a + M_b = 2 + f(b) \le 9 = d_c + 7$. Confirmed across all `205,184` tuples (`/tmp/d6crit/check5_pushdown.py`: exact $\max(M_a + M_b - d_c) = 7$).
2. **Lemma P10-B (`|U| = 4`, Lemma R2 $K_3$-killer $\implies \Delta \ge 7$):** Kills $C_0 = K_3$ via $|E(H)| \le \max(2\Delta + 10, \Delta + 18, 25) \le 5\Delta - 10$ for all $\Delta \ge 7$. Then $|E(C_0)| \le 2$ gives budget $\le 11 - 10 = 1$, so `PROOF_1A` Theorem 6.3 Subcases 4.1A/B apply **verbatim**. $|U| \le 3$ and $C_0 = \emptyset$ already hold verbatim at $\Delta = 10$. **Zero residuals.**

#### Tier 2 — $\Delta = 9$ ($T = 36$, target $\omega'_2 \le 35$): **100% SAT-FREE (~450–600 LOC over $\Delta = 10$)**
1. **Lemma P9-A (`|U| = 0`):** Lemma R4 (`|E(F)| ≤ 33` for $n \le 11$ + superadditivity of `(0, 3, 10, 17, 26, 33)`), subsumed by Lemma P8-A.
2. **Lemma P9-B (`|U| = 3`):** Lemma R3 forbids $C_0 \in \{K_5, K_5-e, K_5-2K_2\}$ as subgraphs of $H$ for all $\Delta \ge 5$, capping $|E(H - U)| \le 8 \implies 3(9) + 8 = 35$.
3. **Lemma P9-C (`|U| = 4, |E(C_0)| \le 2`):** Unify $C_0 = \emptyset$ with $|E(C_0)| \in \{1, 2\}$ (budget $\le 11 - 9 = 2$); **pure `P3_weak` alone** leaves `0` survivors across all 4 feasible 4-vertex graphs / `6,119` canonical tuples (`/tmp/d6crit/check5_u4_d98_counts.py`), giving a 15-line algebraic proof.
4. **Lemma P9-D (`|U| = 5`):** `M1_p3weak` + $P_3$-in-$K_4$ (or uniform `M2_p3weak`, `0` survivors for all $\Delta \ge 7$). **Zero residuals.**

#### Tier 3 — $\Delta = 8$ ($T = 31$, target $\omega'_2 \le 30$): **100% SAT-FREE (~500–700 LOC over $\Delta = 9$)**
1. **Lemma P8-A (`|U| \in \{0, 1, 2\}`):** Exact $\mathrm{ex}(d, P_5) = 6\lfloor d/4 \rfloor + \binom{d \bmod 4}{2}$, bipartite `T2m` bound on $F[N(v), R]$ (no $N$-$R$-$N$-$R$-$N$ $P_5$), and $|R| = 1$ $P_3$-avoidance ($v - w_1 - r - w_2 - w_3 - w_4 - v$) prove $|E(F)| \le 14, 22, 30$ for $n \le 7, 9, 11$ (`/tmp/d6crit/check5_d987.py`), superadditive as `(0, 3, 10, 14, 22, 30)`, closing $|U| = 0, 1, 2$ at $\Delta = 8$.
2. **Lemma P8-B (`|U| = 3`, Extended Lemma R3 `ExtR3` + 10-line closure of last two 7-edge graphs):** Exhaustive check (`/tmp/d6crit/check5_d987.py`) shows **6 of the 8** 5-vertex graphs with $|E| \ge 7$ (all four with $|E| \ge 8$ plus the two 7-edge graphs `[2,2,3,3,4]` and `[2,3,3,3,3]`) admit **zero** strongly adjacent external edges $uw$ avoiding $C_6$ (no $P_5$ pair in $S_u$ or $S_w$, no $P_4$ between $S_u$ and $S_w$, uncovered set independent in $C_0$), forcing $V(C_0)$ to be a 5-vertex cover and reducing to $|U| = 5$ (closed for ALL $\Delta \ge 6$!). For the remaining two 7-edge graphs at $\Delta = 8$, $|E(H)| \ge 31$ forces $|E(G[U])| = 0, e = 0$: $K_2 \vee \overline{K_3}$ has $c_{u_i} \le 3 \implies |S_{u_1}^0 \cap S_{u_2}^0 \cap S_{u_3}^0| \ge 3$ ($K_{3,3}$); $K_4 + \text{pendant}$ avoids $u_i - a - q - b - u_j - w - u_i$, forcing either $c_{u_3} \le 3$ ($K_{3,3}$) or $c_{u_3} = 4, c_{u_1}, c_{u_2} \le 1$ (`P3_weak` centered at $u_1$).
3. **Lemma P8-C (`|U| = 4, |E(C_0)| \le 2`):** Budget $\le 3$; `M2` (`P3_weak + P3+u + 2K2 + comp_tri`) leaves **`0` survivors** across all 7 feasible 4-vertex graphs (`/tmp/d6crit/check5_d987.py`).
4. **Lemma P8-D (`|U| = 5`):** `M2_p3weak` (`0` survivors). **Zero residuals.**

#### Tier 4 — $\Delta = 7$ ($T = 26$, target $\omega'_2 \le 25$): **4 OF 6 CASES ANALYTICAL; TINY RESIDUAL SAT ON `|U| ∈ {2, 3}` ONLY**
1. **`|U| = 5`:** CLOSED analytically (`M2_p3weak`, `0` survivors).
2. **`|U| = 4`:** CLOSED analytically: $C_0 = K_3$ via Lemma P10-B (`24 ≤ 25`); $C_0 \in \{\emptyset, K_2\}$ via `M2` (`0` survivors); **$C_0 = P_3$** via our **new 7-rule $P_3$-killer** (non-edge $P_3$-bridge, $G[U]$-$P_3$ + $C_0$-$P_3$, $r_u^{C_0}$-safe $P_3$-degree-cap $d_u + e_u \ge 1 + c_q$ when $m_u = \emptyset$, $G[U]$-$P_4$ + $C_0$-edge, $2K_2$ + common $C_0$-nbr, $K_2 + u$ + $C_0$-edge, $G[U]$-$P_3 + u$ + common $C_0$-nbr), collapsing `1,518 → 0` survivors (`/tmp/d6crit/check5_d7_p3_v3.py`).
3. **`|U| = 1`:** CLOSED analytically: `ExtR3` forbids any 4-vertex subgraph with $\ge 4$ edges inside $F[N(v)]$, so every component of $F[N(v)]$ is a tree or isolated $K_3$ ($|E(F[N])| \le 4, 6, 6$ at $d = 5, 6, 7$), proving $|E(F)| \le 18$ on $n \le 9, \Delta \le 7$ (with $R = K_3$ $C_6$ rule at $d = 5$ and `/tmp/d6crit/check5_n9_d6.py` for $T_6$ at $d = 6$), and all multi-component partitions give $\le 16$.
4. **`|U| = 0`:** CLOSED analytically: same `ExtR3`-neighborhood bound proves $|E(F)| \le 25$ on $n \le 11, \Delta \le 7$ (`d = 7`: $7+6+9+3=25$; `d = 6`: $\le 25$; `d = 5`: exact check over all 8 `ExtR3`-free 5-vertex $R$ with $|E(R)| \in \{6, 7\}$ gives $\le 24$ in `/tmp/d6crit/check5_n11_d5.py`), and all multi-component partitions give $\le 21$.
5. **Exact Residual Cases at $\Delta = 7$ (ONLY TWO FAMILIES):**
   - **R7-A (`|U| = 2`, $d = 3$):** Single `{C_6, ExtR3}`-free component $C_0$ on $|V(C_0)| = 7, |E(C_0)| = 12$ (since $n \le 6 \implies \le 9$ and `n = 7, m = 13` is UNSAT under `{C_6, ExtR3}`, `/tmp/d6crit/check5_d7_final.py`), forcing $|E(G[U])| = 0, e = 0$, and $|I_0| \le \Delta + 1 = 8$ ($n \le 17$).
   - **R7-B (`|U| = 3`, $d = 2$):** Finite catalog of ~`23` non-isomorphic `{C_6, ExtR3}`-free $H[W]$ ($|W| \in \{4, 5, 6\}$, $|E(H[W])| \in \{5, 6, 7\}$: $K_3 \sqcup K_3, K_3 \sqcup P_3, K_4, K_4-e$, plus `~19` connected 5-vertex graphs), with $|E(G[U])| + e \le |E(H[W])| - 5 \le 2$ ($G[U] \in \{\overline{K_3}, K_2 \sqcup K_1, P_3\}$) and $|I_0| \le 12$ ($P_3$) or $\le 13$ ($K_2 \sqcup K_1, \overline{K_3}$), so $n \le 22$ (`~40–45` total leaves).

### D.3 Residual SAT Specification & Tiny Pilot Spec (`Fixed-H[W] + Fixed-G[U]`)

Empirical testing (`/tmp/d6crit/task-94` vs. `check5_fixedW_sanity.py`) revealed a critical design rule: **free-$W$ Tutte–Berge SAT hits $|W|!$ symmetry blowup (`> 10 s`), whereas fixing $H[W]$ and $G[U]$ up to isomorphism solves every tested leaf in `0.03–0.25 s`!**
- **Variables:** Active vertices $V = U \sqcup W \sqcup I_0$ ($n = u + w + \text{max\_I0}$, padding $I_0$ with optional isolated vertices so **one leaf covers ALL $0 \le |I_0| \le \text{max\_I0}$**!). All $\binom{n}{2}$ $G$-edge variables $e(a, b)$ (leaving $G[W], G[W, I_0], G[I_0]$ fully free for non-$H$ bridges), plus $H$-edge variables $c(a, b)$ **ONLY** on $\mathcal{P}_H = \binom{U}{2} \cup (U \times W) \cup \binom{W}{2} \cup (U \times I_0)$ (`52–66` vars — ZERO clique variables inside $I_0$ or $W \times I_0$!), plus `atMostSeq` ($\deg_G \le \Delta$), `atLeastSeq` ($|E(H) \setminus E(H[W])| \ge T - |E(H[W])|$), and `lex_ge_enc` auxiliaries on $I_0$.
- **Constraints & Symmetry Breaking:** Unit clauses fixing $H[W]$ and $G[U]$; $c \to e$; pairwise strong adjacency on disjoint pairs of $\mathcal{P}_H$; `lex_ge_enc` sorting $I_0$ in lex-decreasing order of $(c(0, x) \dots c(u-1, x), e(0, x) \dots e(u+w-1, x))$ (breaks $|I_0|!$ and pushes padded dummy vertices to the tail); CEGAR $C_6$ cuts pruned by `drat-trim -c` and proved sound in Lean via `validC6Tuple`.
- **Measured sanity checks (`/tmp/d6crit/check5_fixedW_sanity.py`, zero LRAT):**
  - SAT controls: `D=6 T=19 |U|=4 W=∅ G[U]=K4-e |I0|≤12` $\to$ **SAT (`0.019 s`)**; `D=6 T=20 |U|=5 W=∅ G[U]=K5 |I0|≤10` $\to$ **SAT (`0.008 s`)**.
  - Real $\Delta = 7, T = 26$ leaves: `R7-A` `W=K4·K4, G[U]=∅, |I0|≤8` (`2,630` vars / `5,615` cl) $\to$ **UNSAT (`0.033 s`, `250` cuts)**; `R7-B` `W=K4+pend` (`P3`: `0.141 s`, `∅`: `0.243 s`), `W=K2∨3K1` (`P3`: `0.127 s`), `W=2K3` (`K2`: `0.165 s`), all `≤ 4,567` vars / `≤ 10,171` clauses — **smaller than $\Delta = 5$'s max CNF!**
- **Tiny $\Delta = 7$ Pilot Spec (`< 15 min`, `< 1.5 GB` RSS, `/tmp/d7_tb_pilot/` only, 1 job at a time via `run_low_d5.sh 1500`):** (1) Enumerate exact canonical `{C_6, ExtR3}`-free catalog for R7-A and R7-B (`< 5 s`); (2) Run CEGAR $\to$ `drat-trim` $\to$ binary LRAT $\to$ `cake_lpr_safe` on 5 hardest real leaves (`K4·K4`, `K4+pend/∅`, `K2∨3K1/∅`, `2K3/K2`, `K4/∅`) + 1 SAT control (`D=7 T=25 |U|=5 W=∅ G[U]=K5 |I0|≤15`); (3) **GO** if all 5 real leaves certify `s VERIFIED UNSAT` in `< 30 s`, `< 20 MB` LRAT, and `< 500 MB` `cake_lpr` RSS each (projecting full $\Delta = 7$ certification in `< 10 min` CPU, `< 100 MB` `.lrat.xz`).

---

## Section E — Check (4): Concrete Cheaper Routes to Close $\Delta = 6$ (and $\Delta = 7..10$), Ranked with Cost/Risk & Box-Safe Pilots

Every pilot below strictly obeys the live box envelope: **1 solver job at a time** (via `run_low_d5.sh 1500`), **`< 1.5 GB` RSS**, **`/tmp` only** (zero bytes on `/workspace`), **`< 15 min` total wall**, `W = 29` untouched.

### Rank #1 (Overall & for $\Delta = 7..10$) — Push `PROOF_1A` Down Analytically ($\Delta \ge 8$ SAT-Free) + Fixed-$H[W]$ Tutte–Berge Residual SAT ($\Delta = 7$)

- **How it beats blind `ReducedWitness` SAT:** Blind `ReducedWitness` for $\Delta = 7..10$ faces `254 + 442 + 639 + 958 = 2,293` cells and base CNFs up to `170,903 vars / 1,608,592 clauses` (completely infeasible). Our pushdown design (§D / [PUSHDOWN_DESIGN.md](file:///workspace/research/STRC6/d6/PUSHDOWN_DESIGN.md)) eliminates **$\Delta = 10, 9, 8$ 100% SAT-free** (zero external TCB, ~`1,130–1,480` incremental Lean LOC over `PROOF_1A`) and closes **4 of 6 cases at $\Delta = 7$ analytically** ($|U| \in \{0, 1, 4, 5\}$), leaving only `~40–45` tiny fixed-$(H[W], G[U])$ leaves at $|U| \in \{2, 3\}$ (`2,630–4,567` vars, `0.03–0.25 s` each in PySAT CEGAR).
- **Estimated Cost & Risk:**
  - $\Delta = 10, 9, 8$: `0` SAT CPU, `0` LRAT disk, `~2.0 GB` Lean RSS (`-M 3000`), `2–3` Lean build/verify sessions. **Risk: Low (15–20%)** — main work is routine Lean translation of elementary lemmas (`ExtR3`, $P_5$-free, `T2m`, `M2_p3weak`, $K_3$-killer).
  - $\Delta = 7$: `< 10 min` SAT+LRAT+`cake_lpr` CPU, `< 100 MB` `.lrat.xz` on `/tmp`, `< 500 MB` peak `cake_lpr` RSS, `1–2` Lean sessions (`~600–800` LOC for the $P_3$-killer, `ExtR3`-neighborhood bound, and fixed-$H[W]$ bridge). **Risk: Low–Medium (20–30%)** — main effort is proving exhaustiveness of the tiny `~23`-graph $H[W]$ catalog for $|U| \in \{2, 3\}$ in Lean.
- **Tiny Pilot (`< 10 min`, `< 1.5 GB`, `/tmp/d7_tb_pilot/`):** Exact 6-leaf spec in §D.3 (`K4·K4`, 4 hardest `|U| = 3` leaves, plus `D = 7, T = 25` hairy $K_5$ SAT control).

---

### Rank #2 (Best Route for $\Delta = 6$ — Lowest Lean Risk) — Enhanced `ReducedWitness` with `(e1)+(e2)+(e2-r9)` + Tutte–Berge `n'`-Cap + `S11`-Bridge Binary Cuts + Intra-`S` Symmetry Breaking + `not2a` + Selective `CubeTree` C&C

- **Five concrete upgrades slashing `FEASIBILITY.md`'s $\Delta = 6$ pipeline:**
  1. **Apply `(e2)` + our new `(e2-r9)` (§C.2–C.3):** Collapses `r₀ = 9..12` from `92` cells / `335` leaves (`n ≤ 34`) down to **`14` cells / `39` tiny leaves (`n ≤ 14`)** — completely wiping out the feared `r₀ = 9` (`d_min = 3`) peak RSS band!
  2. **Import `CCKP43` ($\mu(H) \le 5$) + Tutte–Berge + analytical `|U| = 5` closure as an `n'`-cap:** Every active counterexample at $\Delta = 6, T = 21$ must have $|U| \le 4$, forcing **$n' = |V(H)| \le 24$** (`|U| = 4 \implies \le 22`, `|U| = 3 \implies \le 24`, `|U| = 2 \implies \le 21`, `|U| \le 1 \implies \le 16`). This immediately lops off the `n = 25..30` tail of `r₀ = 8` (`54` largest leaves) and `n = 25..26` of `r₀ = 7` (`2` leaves), dropping peak `nvars` from `12,265` to `~7,800` and total leaves to **`~226`** (close to $\Delta = 5$'s `180`!).
  3. **Upfront `S11`-bridge binary clauses + selective `T2m` + mandatory `not2a`:** On **6 of the 9 profiles** at `r₀ = 8` ($k_{11} \ge 1$), `0 - s* - 1 - b - o - a - 0` simplifies under profile unit clauses to **binary clauses `¬e(o, a) ∨ ¬e(o, b)`** (`~500` clauses, `0` aux vars, instant unit propagation, 1-line Lean sound!). Disable cubic `T2a` for $|O| \ge 8$ (avoiding `133k–236k` clause blowup) and emit `T2m_anchor_OSO` (`~2–4k` clauses) selectively on mid-`n` `r₀ = 8` (`n = 15..20`).
  4. **Intra-block `S`-symmetry breaking (`ProfileSortD6`) + Totalizer encoding:** `ProfileSortD5` left `k11! × k10! × k01!` (up to `5! × 3! = 720×` at $\Delta = 6$) unbroken inside `S`! Sorting vertices inside each of `S11, S10, S01` by lex adjacency to `O` (identical to `lex_ge_enc` on `O`, `~100` Lean LOC) breaks intra-`S` symmetry; switching `atMostSeq`/`atLeastSeq` to Totalizer (already validated in `d5_batch/reenc/`) cuts `cake_lpr` RSS by `~15%`.
  5. **Selective binary `CubeTree` C&C (depth 3–5) on `r₀ = 8` peak leaves only:** Only split leaves exceeding `10 MB` LRAT (branching on 3–5 high-degree `e(s, o)` variables; `~150` Lean LOC for `CubeTree.covers`).
- **Estimated Cost & Risk:** `1–6` CPU-hrs (vs. `FEASIBILITY.md`'s `10–60+`), `80–350 MB` `.lrat.xz` on `/tmp`, `< 1.2 GB` peak `cake_lpr` RSS (with C&C on any `> 10 MB` `r₀ = 8` leaf), `~1,400–2,000` new Lean LOC (`3–4` sessions). **Risk: Medium (30–40%)** — concentrated strictly in the remaining `r₀ = 8, n = 16..22` unsplit-by-`(e1)` band (especially the 3 profiles with $k_{11} = 0$: `(0,5,1), (0,4,2), (0,3,3)`).
- **Tiny Pilot (`< 12 min`, `< 1.5 GB`, `/tmp/d6_rw_pilot/`, 1 job at a time via `run_low_d5.sh 1500`):**
  1. **Corrected SAT control:** `(15, 7)` $T = 20$ unsplit (must return `SAT` recovering exact hairy $K_5$ with `degs = 1^10 6^5, min r₀ = 7` — replacing `FEASIBILITY.md`'s flawed `(15, 9)` and `NEXT_STRC6`'s UNSAT `(15, 6)`!).
  2. **Hardest post-`(e2-r9)` `r₀ = 9` leaf:** `(14, 9)(0,4,3)` (`not2a + T2m`) — verifies the entire `r₀ ≥ 9` ceiling is trivial.
  3. **Peak `r₀ = 8` phase-transition leaves (4 leaves):** `(18, 8)(0,5,1)`, `(18, 8)(0,4,2)`, `(20, 8)(0,3,3)`, and `(18, 8)(1,4,1)` (with `S11`-bridge binary clauses + intra-`S` lex + `not2a + T2m`), capped at `120 s` CEGAR + `120 s` LRAT + `60 s` `cake_lpr` each.
  4. **Go/No-Go:** GO if `(15, 7)` recovers hairy $K_5$ AND all 5 real leaves certify `s VERIFIED UNSAT` in `< 60 s`, `< 40 MB` LRAT, `< 1.0 GB` `cake_lpr` RSS (or `< 1.0 GB` after depth-3 C&C).

---

### Rank #3 (Best Alternative / Hybrid for $\Delta = 6$ — Lowest Peak RSS) — Hybrid Tutte–Berge Fixed-$H[W]$ SAT (`|U| ∈ {3, 4}`) + Small-$n$ `ReducedWitness` (`|U| ≤ 2`, $n \le 21$)

- **How it works:**
  - `|U| = 5`: **ALREADY CLOSED analytically** (`M2_p3weak` + 3-tuple bridge closure, §3.1 of `LARGE_DELTA_OUTLINE_v2`).
  - `|U| = 4, C_0 = ∅`: **ALREADY CLOSED analytically** (`0` survivors in `/tmp/d6crit/check5_d6_u4.py`).
  - `|U| = 4, C_0 ∈ {K_3, P_3, K_2}`: Only **~`21` fixed-`(C_0, G[U])` leaves** (`n ≤ 17..22`, `3,000–4,500` vars; our sanity checks solved `W=K_3, K_2, |I_0|≤10` in **`0.399 s`** and `W=P_3, 2K_2, |I_0|≤12` in **`0.640 s`**!).
  - `|U| = 3`: Only `~30–40` `{C_6, ExtR3}`-free graphs $H[W]$ ($|W| \le 6, |E| \in \{3..7\}$) $\times$ feasible $G[U]$ $\approx$ `~80–120` fixed-$(H[W], G[U])$ leaves (`n ≤ 20`, `< 4,500` vars).
  - `|U| ≤ 2` (`n ≤ 21`, with `|U| ≤ 1` having `n ≤ 16`): Route directly to `ReducedWitness` restricted to `n' ≤ 21` (or `|U| ≤ 1` to `n' ≤ 16` and `|U| = 2` to fixed-`H[W]`), avoiding Lean cataloging of 9- and 11-vertex graphs!
- **Estimated Cost & Risk:** `15–90 min` SAT+LRAT+`cake_lpr` CPU, `< 150 MB` `.lrat.xz` on `/tmp`, **`< 600 MB` peak `cake_lpr` RSS** (completely dodges `r₀ = 8`'s `n = 22..30` cliff!), `~1,800–2,500` Lean LOC (`3–5` sessions; main Lean effort is certifying exhaustiveness of the `|U| = 3` component catalog). **Risk: Medium (30–40%)** — SAT risk is VERY LOW; risk is Lean catalog complexity at `|U| = 3`.
- **Tiny Pilot (`< 10 min`, `< 1.5 GB`, `/tmp/d6_tb_pilot/`):** Run CEGAR $\to$ `drat-trim` $\to$ binary LRAT $\to$ `cake_lpr_safe` on 5 hardest leaves (`|U| = 4`: `(K_3, K_2, |I_0|≤10)`, `(P_3, ∅, |I_0|≤15)`, `(P_3, 2K_2, |I_0|≤15)`, `(K_2, ∅, |I_0|≤15)`; `|U| = 3`: `(K_4, ∅, |I_0|≤14)`) + 2 SAT controls ($G_3^{(2)}$ at $T = 19$ and hairy $K_5$ at $T = 20$).

---

### Rank #4 (Complementary Paper/SAT Booster for `r₀ = 8`) — Lemma E2 Bipartite-Component Bound at `r₀ = 8` + Pure `CubeTree` C&C

- **Mechanism:** Even though `(e1)` (`no_P3_in_O`) fails at `r₀ = 8` (`d_min = 2`), **Lemma E2** (`c6free_O_P3_unique_nbr`, already proved in Lean for ALL $\Delta, r_0$) STILL holds at `r₀ = 8`! It forces every connected component $K$ of $G'[O]$ of size $\ge 3$ to be bipartite with all vertices on each side sharing a **single** $S$-neighbor (only `1` or `2` $S$-neighbors total for the entire component $K$, capping $|V(K)| \le 2(\Delta - 1) = 10$ and giving an instant upfront clause block on $O$-paths!). Paired with `CubeTree` C&C, this is the clean fallback if Rank #2's `r₀ = 8` pilot shows any leaf exceeding `1.0 GB` RSS.
- **Estimated Cost & Risk:** `~200–350` Lean LOC, `0` extra compute; **Risk: Medium** (helps bound `|O|` at `r₀ = 8` on paper, needs verification before coding).
- **Tiny Pilot (`< 5 min`, pure Python, `/tmp/d6_r8_e2/`):** Test what exact `max |O|` Lemma E2 + `T2m` + `S11`-bridge force at `r₀ = 8` on the 3 hardest `k11 = 0` profiles (`(0,5,1), (0,4,2), (0,3,3)`).

---

### Rank #5 (REJECT) — Blind `ReducedWitness` SAT as Scoped in `FEASIBILITY.md` (Pre-`(e2-r9)`, No `n'`-Cap, Unbroken Intra-`S` Symmetry)

- Strictly dominated by Ranks #1–#3 on RSS (`2–6+ GB` cliff), disk (`0.8–5+ GiB` LRAT), CPU (`10–60+` hrs), and coverage (only touches $\Delta = 6$, useless for $\Delta = 7..10$).

---

## Section F — Check (6): Final Ranked Action Plan, Go/No-Go Criteria, and Verdict

### F.1 Recommended Execution Order (Closing the ENTIRE $k = 3$ Gap $\Delta \in \{6, 7, 8, 9, 10\}$)

1. **Step 1 (Highest ROI, 0 SAT, Immediate): Formalize `ld3/PROOF_1A` ($\Delta \ge 11$) + Tier 1–3 Pushdown to $\Delta \ge 8$ (100% SAT-free!).**
   - *Immediate quick win:* Adding just Lemma P10-A (2-line fix to Theorem 7.5 line 500) + Lemma P10-B ($K_3$-killer) lands **$\Delta \ge 10$** for only `~180` extra LOC; adding P9-A..D and P8-A..D lands **$\Delta \ge 8$** completely SAT-free (`0` `W = 29` contention, `0` external TCB).
   - *Go/No-Go Gate 1:* Lean rebuild passes under `run_low_d5.sh 3000` with `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` and zero `sorry`/`native_decide`.
2. **Step 2 (Tiny `< 10 min` Pilot $\to$ Close $\Delta = 7$): Run the §D.3 6-leaf Fixed-$H[W]$ Tutte–Berge pilot on `/tmp/d7_tb_pilot/`.**
   - *Go/No-Go Gate 2:* **GO** if all 5 real $\Delta = 7$ pilot leaves certify `s VERIFIED UNSAT` via `cake_lpr_safe` in `< 30 s`, `< 20 MB` LRAT, and `< 500 MB` RSS each, and the `T = 25` control recovers hairy $K_5$. Then formalize Tier 4 (`|U| ∈ {0, 1, 4, 5}` analytical + `~40–45` fixed-$H[W]$ leaves for `|U| ∈ {2, 3}`), closing **all $\Delta \ge 7$**!
   - *Fallback if NO-GO on any single leaf:* Fix `(c_u)` degree profiles on $U \times W$ or apply depth-2 `CubeTree` C&C (guaranteed `< 1 GB` RSS).
3. **Step 3 (Head-to-Head `< 25 min` Pilots $\to$ Close $\Delta = 6$): Run Rank #2's `/tmp/d6_rw_pilot/` (`< 12 min`) AND Rank #3's `/tmp/d6_tb_pilot/` (`< 10 min`) sequentially on `/tmp` (only when the memory gate is open), then pick the winner.**
   - *Go/No-Go Gate 3 (for committing to a full $\Delta = 6$ certified batch):*
     - **Choose Rank #2 (Enhanced `ReducedWitness`)** if all 5 real pilot leaves (`(14,9)` + four peak `r₀ = 8` leaves) clear `cake_lpr_safe` in `< 60 s`, `< 40 MB` LRAT, `< 1.0 GB` RSS (or after depth-3 C&C), AND projected total `.lrat.xz` `< 300 MB` / CPU `< 6 hrs` (reuses `d5_batch` Lean machinery almost verbatim!).
     - **Choose Rank #3 (Hybrid Tutte–Berge Fixed-$H[W]$)** if Rank #2's `r₀ = 8` leaves exceed `1.0 GB` RSS / `60 s` EVEN with C&C, while Rank #3's 5 pilot leaves all clear in `< 30 s`, `< 20 MB` LRAT, `< 500 MB` RSS!
     - **HOLD / ABORT $\Delta = 6$ SAT** if BOTH pilots breach `1.5 GB` `cake_lpr` RSS or `120 s` per leaf — in which case invest first in Rank #4's Lemma E2 `r₀ = 8` bound on paper.

### F.2 Summary Assessment of `STRC6/d6/FEASIBILITY.md`

- **What is sound:** `est.py` implements `lemma4_bounds` arithmetic exactly (`151` cells at $\Delta = 6, T = 21$; `34, 72, 254, 442, 639, 958` across $\Delta = 4..10$); all cited $\Delta = 5$ and $\Delta = 7..10$ base tables check out; the core conclusion (reject blind `ReducedWitness` SAT for $\Delta = 7..10$, pilot before committing at $\Delta = 6$, push `PROOF_1A` down + compare Tutte–Berge SAT) is right.
- **Five fixes required before acting on the note:**
  1. Replace the invalid `(15, 9) T = 20` SAT control (and `NEXT_STRC6`'s UNSAT `(15, 6)`) with **`(15, 7) T = 20`** (hairy $K_5$'s true `ReducedWitness` cell);
  2. Correct the apples-to-oranges `(16, 8)` `3,300`-cut alarm (real `light + T1 + T2a + T2b` takes `50–100` cuts / `0.2–1.5 s`);
  3. Correct the understated leaf CNF scaling (`T2a` blows up `6.5×–8.9×` to `133k–307k` clauses; `not2a` is mandatory on large `n`);
  4. Correct the misdiagnosed Lean emitter/Soundness RSS (`1.90 GB` is the fixed Lean/Mathlib import baseline, only `+4.1 MB` from 1 leaf to 180 leaves, and `EmitC6_D5` already streams per band);
  5. Update the `(e2)` and pushdown outlook with our verified results: `(e2)` is **proved** AND extends to collapse `r₀ = 9` (`108 → 21` leaves, `n ≤ 14`), `PROOF_1A` pushes down **100% SAT-free to $\Delta \ge 8$**, and $\Delta = 7$ collapses to `~40–45` tiny `< 0.25 s` fixed-$H[W]$ leaves.

Verdict: SOUND-WITH-FIXES
