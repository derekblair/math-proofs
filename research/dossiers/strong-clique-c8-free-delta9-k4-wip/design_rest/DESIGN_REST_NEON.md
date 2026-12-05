# DESIGN_REST_NEON — Sections 4–7: Concrete Lean Design for `(0,7)`, `(2,5)/(1,6)`, and `(7,0)` at $k = 4, \Delta = 9$

> **Session:** NDREST (read-only on repo; outputs in `/workspace/research/STRC6/k4d9_lrev_scratch/rest/`).
> **Continuation of:** `k4d9/design_rest/DESIGN_REST.md` (§§1–3).
> **Epistemic labels:** Every factual, quantitative, and mathematical claim is marked **[VERIFIED]** (directly inspected in repo files or measured/replayed by Python scripts in `/workspace/research/STRC6/k4d9_lrev_scratch/rest/`) or **[CONJECTURE]** (engineering estimate for Lean module packing, memory footprint, or compile cost, not run through `lean`/`lake`).
> **Scratch scripts backing all measurements:**
> - `/workspace/research/STRC6/k4d9_lrev_scratch/rest/survey_07_25_16.py`
> - `/workspace/research/STRC6/k4d9_lrev_scratch/rest/survey_70.py`
> - `/workspace/research/STRC6/k4d9_lrev_scratch/rest/survey_70_trees.py`
> - `/workspace/research/STRC6/k4d9_lrev_scratch/rest/survey_70_part3.py`

---

## Executive Summary of Key Discoveries

1. **Cell `(0,7)` needs only ~6 tiny Lean modules [CONJECTURE], zero `HamCert`, and zero $\Delta \le 9$ hypothesis [VERIFIED]:** `SCCyc(9..15)` closes all 7 cycle lengths in **15 leaves / 7 branches / 30 unit-propagations / 379 $C_8$-forbids** total, and extending `K4D10M.Ladder` to $m \le 15$ gives $U_c(15) = 42 < 43$ directly [VERIFIED]. `TwoK4` does not shorten `(0,7)` [VERIFIED].
2. **`TwoK4` variants tested [VERIFIED]:**
   - `K4 + (K4 − e)` is **FALSE** under `SC + C8-free + Δ ≤ 9` (explicit 8v counterexample in §5.1) [VERIFIED].
   - `K4 + C4` is **FALSE** under `SC + C8-free + Δ ≤ 9` (explicit 8v counterexample in §5.1) [VERIFIED].
   - **`(K5 − e) + K3` (`K5mK3`) is TRUE** (a ~20-line corollary of already-built `K4D9B.SCCut.sc_cut` via $P_5 + P_3$) [VERIFIED].
3. **B3 `(2,5)`/`(1,6)` — massive pure-math simplification + two hidden gaps exposed [VERIFIED]:**
   - `TwoK4` + `K5mK3` collapse **100%** of the pure-math closures `[3,3]` (55/55), `[3,2]` (124/124 all, 123/123 conn), `[4,1]` (1/1), `7+6` (12v), `8+6` (13v, even without `HamCert`), and `7+7` (13v) to short Turán/Mantel corollaries [VERIFIED].
   - **Do NOT rebuild B0 (1,331 built modules):** `TwoK4`/`K5mK3` kill 0/30 of `Deg9SatEdge`, 0/1 of `T10`, and only 6/14 of `QH25`, so none of the B3 bridge lemmas are eliminated by `TwoK4` [VERIFIED].
   - **Hidden Gap 1 (missing from B0):** Stage-2 9v canonicalisation (1,858 `.iso` certificates mapping `K4D9Z.Surv` to `bank9_reps`) was neither saved in `b0data.pkl` nor emitted in `buildB0_list.txt`; B3 must add ~19 light `.iso` modules (`K4D9B.C9.M0..18`) [VERIFIED].
   - **Hidden Gap 2 (`HamCert` not needed!):** `K4D10Y` (`H8`, 690 modules) is not symlinked in `k4d9/lean_probe/src/` and is **not needed anywhere** in `(0,7)`, `(1,6)`, or `(2,5)` [VERIFIED]. Furthermore, `max_{A ∈ bank11} e(A) = 26` (`149` at $e=25$, `6` at $e=26$, `0` at $e \ge 27$), so $U_{\text{sc}}(11) \le 26$ (and thus `(1,6)`) does not even need `S11`, `D.All`, or `Q.Q0..2` [VERIFIED].
4. **Cell `(7,0)` — major architectural breakthrough: ~42–49 modules instead of 1,000–3,000 [VERIFIED / CONJECTURE]:**
   - **Finding A (`Cl9A` closes 100%):** The 8 rules ALREADY proved in `K4D9A.Close.cl9a_of` close **791/791 raw and 273/273 orbits** of all `w70d`-bad vectors at $g = 0$ (plus 167/167 at $g = 1$ and 26/26 at $g = 2$ — **0 OPEN**), with **zero `ext7`, zero `K4P`, and zero `Aut(F)` transport** [VERIFIED]. `TwoK4` does not help `(7,0)` [VERIFIED].
   - **Finding B (`w70lib10` / `s7_try` bit-splitting trees explode at $\Delta = 9$):** Weak `p`-split at `BASE = 3` ($n_P \ge 4$) loses all 3-$F$ and 4-$F$ weight-8 cycles (since $r = 4 - 2 = 2 < 3$), exploding to 59,914 leaves on `p = 4` alone (and still >30,000 leaves even with `Cl9A`); direct `s7_try` aborts >15,000 leaves even with `Cl9A`; exact `p5`-split has 6,392 leaves on `p5 = 0` alone [VERIFIED].
   - **Finding C (Architecture B — 7v iso-classification + `NTree`):** Classify all **1,044** 7-vertex graphs $F$ via ALREADY-BUILT `K4D9Q.Sound.level_step` (`cores = []`, `th = 0`, `Emax = 21`: only **3,131 non-rejected masks** total across `L1→L7`, ~20–23 tiny `decide +kernel` modules), then close all **1,043/1,043** non-empty $F$ (for $\sum n \ge 22 + |F|$, covering all $g \ge 0$ at once) via an `Inductive NTree` `decide +kernel` checker calling `W70Closes` + `Cl9A` (**8,784 leaves / 16,525 nodes total**, avg 8.42 leaves/graph, max 196, **0 OPEN**, 100% verified by exact standalone `Bool` mirror, ~18–22 tiny modules) [VERIFIED; module packing CONJECTURE].

---

## 4. Cell `(0,7)`: Concrete Lean Plan (`SCCyc(9..15)` + Ladder)

### 4.1 Mathematical Structure & Exact Certificate Measurements [VERIFIED]

In `K4D9F/MainC.lean`, `OpenCell9 G C hC 0 7` requires: given `U.card = 0`, `compHalfSum (edgeInducedGraph G C hC.1) U = 7`, `∀ K, K.card = 7 → (inK C K).card ≤ 17`, and `C.card + (inducedEdges G U).card ≤ 0 * 9 + hD 7`, prove `C.card ≤ 42`. Since `U = ∅`, every edge of `C` lies in `delGraph (edgeInducedGraph G C hC.1) ∅` (`C.card = (delGraph H ∅).edgeFinset.card`).

1. **`SCCyc(9..15)` (Strong-Clique Circumference $\le 7$):**
   Unlike `K4D10S.CH(9..13)` (116 modules, parametrized by `(n, L)` and requiring $\delta \ge 4$), `SCCyc(L)` acts **solely on the $L$ cycle vertices** (`Fin L` / `0..L-1` with $L \le 15 < 16$) and uses **strong-cliqueness (`SC G C`)** directly: for any two cycle edges $(i, i+1)$ and $(j, j+1)$ at cyclic distance $\ge 3$ around $C_L \subseteq C$ (so they are vertex-disjoint and not already linked by a cycle edge), strong-cliqueness forces at least one of the 4 cross pairs $\{i, i+1\} \times \{j, j+1\}$ to be a $G$-edge (`sc_clause`), yielding $L(L-5)/2$ non-trivial 4-clauses on $G$-edges (18 at $L=9$ up to 75 at $L=15$) [VERIFIED].
   Measured via `k4d9/neon_scripts/gate0b/gate0b.py` in `survey_07_25_16.py` [VERIFIED]:

   | $L$ | SC 4-clauses $L(L-5)/2$ | Leaves | Branches | Unit props | $C_8$-forbs | Max depth |
   |---:|---:|---:|---:|---:|---:|---:|
   | 9 | 18 | 5 | 3 | 7 | 55 | 24 |
   | 10 | 25 | 2 | 1 | 5 | 45 | 33 |
   | 11 | 33 | 2 | 1 | 2 | 35 | 32 |
   | 12 | 42 | 2 | 1 | 4 | 70 | 45 |
   | 13 | 52 | 1 | 0 | 6 | 53 | 59 |
   | 14 | 63 | 2 | 1 | 0 | 41 | 25 |
   | 15 | 75 | 1 | 0 | 6 | 80 | 86 |
   | **Total** | **308** | **15** | **7** | **30** | **379** | **86** |

2. **Strong-Clique Ladder `P_sc(0..15)` closes `(0,7)` WITHOUT `HamCert` and WITHOUT $\Delta \le 9$ [VERIFIED]:**
   Extend `K4D10M.Lad.P` (`k4d10/lean/src/K4D10M/Ladder.lean:18`) by two entries ($m = 14, 15$):
   $$P_{\text{sc}}(0..15) = [0, 0, 2, 6, 12, 20, 30, 34, 40, 46, 52, 60, 66, 72, 78, 84],$$
   i.e., $U_c(1..15) = [0, 1, 3, 6, 10, 15, 17, 20, 23, 26, 30, 33, 36, 39, 42]$ and $h_{D,\text{sc}}(0..7) = [0, 3, 10, 17, 23, 30, 36, 42]$.
   Verified in `survey_07_25_16.py` [VERIFIED]:
   - `ar1`: $\forall m \in [8, 15],\; P_{\text{sc}}(m-1) + 6 \le P_{\text{sc}}(m)$ — **TRUE**.
   - `ar2`: $\forall m \in [8, 15],\, a, b \ge 1,\, a + b = m \implies P_{\text{sc}}(a) + P_{\text{sc}}(b) \le P_{\text{sc}}(m)$ — **TRUE**.
   - `ar3`: $\forall m \in [8, 15],\, a, b \ge 2,\, a + b = m + 1 \implies P_{\text{sc}}(a) + P_{\text{sc}}(b) \le P_{\text{sc}}(m)$ — **TRUE**.
   - `hD_sc_superadd`: $\forall a, b,\; a + b \le 7 \implies h_{D,\text{sc}}(a) + h_{D,\text{sc}}(b) \le h_{D,\text{sc}}(a + b)$ — **TRUE**.
   - `P_sc_le_two_hD_sc`: $\forall m \le 15,\; P_{\text{sc}}(m) \le 2 \cdot h_{D,\text{sc}}(\lfloor m / 2 \rfloor)$ — **TRUE**.
   - Base $m \le 6$: trivial $m(m-1)$; $m = 7$: `hsp` ($2 \cdot 17 = 34$).
   - Inductive step $8 \le m \le 15$: identical to `K4D10M.Lad.lad`, except in the 2-connected $\delta \ge 4$ branch, `KGLow.dirac_two_connected_cycle` (`s = 4`) gives a cycle in $C[S]$ of length $L \in [8, m] \subseteq [8, 15]$; $L = 8$ contradicts `¬ cycleGraph 8 ⊑ G` and $L \in [9, 15]$ contradicts `SCCyc(L)`.
   - Component summation (`U = ∅`, `T = 7`): every component $c$ has $c.\text{supp.ncard}/2 \le 7 \implies c.\text{supp.ncard} \le 15$, so $e(c) \le h_{D,\text{sc}}(\lfloor |c|/2 \rfloor)$, and superadditivity gives $|C| = e(H - \emptyset) \le h_{D,\text{sc}}(7) = 42$ [VERIFIED].

### 4.2 Can `K4D9R.TwoK4` Shorten `(0,7)`? — **NO [VERIFIED]**

- **Inside `SCCyc(9..15)`:** The SC clauses force **$G$-edges**, not $C$-edges; the only $C$-edges known are the cycle $C_L$ itself, which is $K_3$-free (no $K_4$ at all). Hence `TwoK4` cannot fire anywhere in `SCCyc` [VERIFIED].
- **Inside the Ladder:** `TwoK4` *could* eliminate $K_6 \cdot K_6$ at $m = 11$ (lowering $U_c(11)$ from 30 to 29, hence $U_c(15)$ from 42 to 41), just as `LadU.k6k6` did at $\Delta = 10$. However, `U_c(15) = 42` **already** satisfies the target `C.card ≤ 42` without any refinement at $m = 11$, so adding `TwoK4` would only *increase* module count [VERIFIED].

### 4.3 Concrete Lean Module Plan for `(0,7)`

Reuses `K4D10S.ChordSound` (`has`, `add`, `witOK`, `C8free`, `Inv`, `has_add`), `K4D10M.LadA` (`pc`, `dS`, `Conn`, `split_of_not_conn`, `pc_erase`, `pc_split`), `K4D10M.SL` (`SC`), `KGLow.dirac_two_connected_cycle`, and `K4D10F.Ext` (`del_adj`, `card_edgeFinset_delGraph_eq_sum_components`) [VERIFIED].

| # | Module | Purpose / Main Theorem | Est. Size / Memory |
|---:|---|---|---|
| 1 | `K4D9S.SCCycChk` | Core Lean (imports `K4D10S.ChordSound`). Defines `inductive SCT` (`forb`, `unit`, `branch`, `empty`), `scChk L t A F : Bool` (checking SC clause `(i, j)` with cyclic distance $\ge 3$ on $C_L$), and proves `scChk_sound : SC_cyc L g → C8free L g → scChk L t (cyc L) 0 = true → False`. | ~130 lines, ~300 MiB [CONJECTURE] |
| 2 | `K4D9S.SCCycCert` | Imports `K4D9S.SCCycChk`. All 7 certificate trees `t9..t15` (15 leaves, 379 forbs total) + `theorem ok9..ok15 : scChk L tL (cyc L) 0 = true := by decide +kernel`. (If VmHWM exceeds ~700 MiB, split into `Cert1` ($L=9..12$) and `Cert2` ($L=13..15$): +1 module.) | ~120 lines, ~350–500 MiB [CONJECTURE] |
| 3 | `K4D9S.SCCycBridge` | Imports `K4D9S.SCCycCert`, `K4D10M.SL`, `K4D10M.DW`. Bridges `SimpleGraph` + `SC G C` + `¬ cycleGraph 8 ⊑ G` + `cycleGraph L ⊑ C` ($9 \le L \le 15$) to `scChk_sound` via `f : Fin L → V`, proving **`sc_no_cyc : 9 ≤ L → L ≤ 15 → ¬ cycleGraph L ⊑ C`** and **`sc_no_2conn_mindeg4 : 8 ≤ |W| → |W| ≤ 15 → IsTwoConnected C → (∀ v, 4 ≤ C.degree v) → False`**. (Directly reused by B3 `DeltaLe3`!) | ~120 lines, ~550 MiB [CONJECTURE] |
| 4 | `K4D9M.LadderSC` | Imports `K4D10M.LadA`, `K4D9S.SCCycBridge`. Defines `P_sc` ($m \le 15$), `hD_sc` ($t \le 7$), proves `ar1`, `ar2`, `ar3`, `hD_sc_superadd`, and **`lad_sc : SC G C → ¬ cycleGraph 8 ⊑ G → (∀ T, T.card = 7 → pc C T ≤ 34) → ∀ m ≤ 15, S.card = m → pc C S ≤ P_sc m`**. | ~150 lines, ~600 MiB [CONJECTURE] |
| 5 | `K4D9F.C07` | Imports `K4D9F.MainC`, `K4D9M.LadderSC`. Proves `ext_le_sc` (for `T ≤ 7`, `(delGraph H U).edgeFinset.card ≤ hD_sc T`) and **`openCell9_07 : OpenCell9 G C hC 0 7`**. | ~70 lines, ~700 MiB [CONJECTURE] |
| 6 | `K4D9F.B7_07` (or next `B*` step) | Private-import wrapper dropping `c07` from the current best conditional theorem (`K4D9F.B8` / `D6`). | ~25 lines, ~850 MiB [CONJECTURE] |

**Total estimate for `(0,7)`:** **5–6 small modules** (up to 7 if `SCCycCert` is split in two) [CONJECTURE].

---

## 5. Cells `(2,5)` and `(1,6)`: B3 Bridge Plan & `TwoK4` Survey

### 5.1 Soundness of `TwoK4` Variants & Empirical Survey [VERIFIED]

Before auditing B3 item by item, we tested all candidate variants of `K4D9R.TwoK4` (`DESIGN_REST.md` §3) and measured their hit rates across every relevant graph list (`survey_07_25_16.py` and `survey_70_trees.py`) [VERIFIED]:

1. **Variant soundness (`SC G C` + `¬ cycleGraph 8 ⊑ G` + `Δ ≤ 9`):**
   - **`TwoK4` ($K_4 \sqcup K_4$):** **TRUE** (already proved in `K4D9R.TwoK4.two_k4`, 83 lines, $\Delta$-free) [VERIFIED].
   - **`K4 + (K4 − e)`:** **FALSE** [VERIFIED]. Explicit counterexample on 8 vertices: $A = K_4$ on $\{0,1,2,3\}$, $B = K_4 - (6,7)$ on $\{4,5,6,7\}$, $C = E(A) \cup E(B)$, $G = C \cup (A \times \{4,5\})$. Every $C$-edge in $B$ meets $\{4,5\}$, so every pair of disjoint $C$-edges across $A, B$ has a $G$-edge (`SC = True`), `maxDeg(G) = 7 ≤ 9`, and `has_C8(G) = False` (because $\{4,5\}$ is a vertex cut separating $A$ from $\{6,7\}$, and any path in $B$ between $4$ and $5$ has at most 3 vertices, capping cross-cycles at $4 + 3 = 7$) [VERIFIED].
   - **`K4 + C4`:** **FALSE** [VERIFIED]. Explicit counterexample on 8 vertices: $A = K_4$ on $\{0,1,2,3\}$, $B = C_4$ on $(4{-}5{-}6{-}7{-}4)$, $C = E(A) \cup E(B)$, $G = C \cup (A \times \{4,6\})$. Every $C$-edge in $B$ meets $\{4,6\}$ (`SC = True`), `maxDeg(G) = 6 ≤ 9`, and `has_C8(G) = False` (every path in $B$ between $4$ and $6$ has 3 vertices, capping cross-cycles at $4 + 3 = 7$) [VERIFIED].
   - **`K5mK3` ($(K_5 - e) \sqcup K_3$):** **TRUE** ($\Delta$-free) [VERIFIED]. Direct ~20-line corollary of already-built `K4D9B.SCCut.sc_cut`: $\tau(K_5 - e) = 3 \ge 2$, $\tau(K_3) = 2 \ge 2$, every distinct pair in $K_5 - e$ is joined by a 5-vertex $C$-path $P_5$ (even the missing-edge endpoints have 3 common neighbors, hence a $P_5$), and every distinct pair in $K_3$ is joined by a 3-vertex $C$-path $P_3$ ($5 + 3 = 8$). *(Note: `K5m + C4` is also true by $P_5 + P_3$ / $P_4 + P_4$, though `K5mK3` already covers 100% of our pure-math cases.)*

2. **Measured hit rates on full `genc8d7 -D9` enumerations & pure-math partition cases (`survey_07_25_16.py`, `survey_70_trees.py`) [VERIFIED]:**

   | Graph family / case | Total | `TwoK4` ($K_4 \sqcup K_4$) | `K5mK3` ($(K_5 - e) \sqcup K_3$) | Notes |
   |---|---:|---:|---:|---|
   | `11v e=25..29` (all / conn) | 885 / 882 | **710 (80.2%)** / 708 (80.3%) | **846 (95.6%)** / 844 (95.7%) | By $e$ (all): `25`: 487/646 (612 K5mK3), `26`: 175/190 (185), `27`: 42/43 (43), `28`: 5/5 (5), `29`: 1/1 (1) |
   | `11v e=25..29`, $\delta \ge 4$ subset | 117 | 102 (87.2%) | **117 (100%)** | All 117 killed by `K5mK3` alone |
   | `10v e>=22` (all / conn) | 344 / 343 | **145 (42.2%)** / 145 (42.3%) | **246 (71.5%)** / 246 (71.7%) | By $e$ (all): `22`: 96/267 (192), `23`: 44/67 (49), `24`: 4/8 (4), `25`: 1/2 (1) |
   | `10v e>=22`, $\delta \ge 4$ subset | 9 | 8 (88.9%) | **9 (100%)** | Includes $K_6 \cdot K_5$ ($e = 25$) |
   | `9v e>=19` (all / conn) | 397 / 395 | **10 (2.5%)** / 10 (2.5%) | **102 (25.7%)** / 102 (25.8%) | |
   | **`[3,3]`** (two 7v $e=17$ comps) | 55 | **55 / 55 (100%)** | **55 / 55 (100%)** | Pure-math Turán ($\mathrm{ex}(7, K_4) = 16$) |
   | **`[3,2]`** (`6v/7v + 5v`, $e_1+e_2 \ge 25$) | 124 all / 123 conn | **108/124 (87.1%)** / 107/123 (87.0%) | **124/124 (100%)** / **123/123 (100%)** | `TwoK4` misses 16 pairs where the 7v component ($e_1 \in \{15,16\}$) is $K_4$-free (e.g. $K_{2,2,3}$-type); **`K5mK3` kills 100%** (either $e_2 \ge 9 \implies K_5-e$ on 5v and $e_1 \ge 15 > 12 = \mathrm{ex}(7, K_3) \implies K_3$, or $e_2 = 8 \implies K_3$ on 5v and $e_1 = 17$ on 7v $\implies K_5 - e$) |
   | **`[4,1]`** (`part41`, 9v $e=22$ + $K_3$) | 1 | 0 / 1 | **1 / 1 (100%)** | Unique 9v $e=22$ (`idx=379`, $K_3 \vee (I_6 + e)$) contains $K_5$ (`K5m=True`)! |

3. **Measured hit rates inside ALREADY-BUILT B0 banks (`k4d9/lean_probe/gen0b/b0data.pkl`) [VERIFIED]:**

   | B0 bank subset | Count | `TwoK4` | `K5mK3` | Impact on B0 / B3 |
   |---|---:|---:|---:|---|
   | `bank9` total (`ec = {19:326, 20:64, 21:6, 22:1}`) | 397 | 10 | 102 | `sc9 = 13` (8 `TwoK4`), `viable9 = 384` (2 `TwoK4` / 89 `K5mK3`) |
   | `bank10` total (`ec = {22:246, 23:56, 24:4, 25:1}`) | 307 | 111 | 189 | `sc10 = 166` (104 `TwoK4`), `viable10 = 141` (7 `TwoK4` / 45 `K5mK3`) |
   | `bank10` `idx=292` (`T10`, $e = 25$) | 1 | **0 / 1** | **0 / 1** | **Not removed** — `T10` bridge still required |
   | `bank11` total (`ec = {25:149, 26:6}`, **0 at $e \ge 27$!**) | 155 | 49 | 116 | `sc11 = 111` (46 `TwoK4` / 110 `K5mK3`) |
   | `bank11` `QH25` (`K4D9B.Q.Q0..2`, all $e=25$) | 14 | 3 / 14 | 6 / 14 | **8/14 survive even `K5mK3`** — `QH25` bridge still required |
   | `bank11` `Deg9SatEdge` (`K4D9B.D.All`, 25 $e=25$, 5 $e=26$) | 30 | **0 / 30** | **0 / 30** | **Not removed** — `Deg9SatEdge` bridge still required |

   **Engineering conclusion [VERIFIED]:** B0 (1,331 modules) is already compiled and axiom-audited (`BUILD_PLAN_K4D9.md` 11:59). Because `TwoK4`/`K5mK3` eliminate 0/30 of `Deg9SatEdge`, 0/1 of `T10`, and only 6/14 of `QH25`, **do NOT rebuild B0**; instead, reuse all 1,331 B0 modules verbatim and deploy `TwoK4` + `K5mK3` inside B3's **pure-math closures** (`[3,3]`, `[3,2]`, `[4,1]`, `7+6`, `8+6`, `7+7`, and `DeltaLe3`), where they eliminate **all** bespoke graph enumerations and hand `SC-cut` path chases!

### 5.2 Two Critical Architectural Discoveries in B0/B3 [VERIFIED]

1. **Hidden Gap #1 — Stage-2 9v Canonicalisation Is Missing from B0 [VERIFIED]:**
   `K4D9Z.Roots` outputs `K4D9Z.Res g (SV d0 k1 k2)` — membership in the **1,858 labelled** 9v survivors stored across `K4D9Z.Surv` — whereas `K4D9B.S9.M0` and `K4D9B.A9.M0..346` operate on the **397 canonical** `bank9_reps`. Inspecting `k4d9/lean_probe/gen0b/run0b.py`, `b0data.pkl`, and `buildB0_list.txt` confirms the 1,858 `.iso` witnesses (`isoB 9 s (bank9_reps[k]) perm = true`) were never emitted in B0. B3 must generate ~19 light `.iso` modules (`K4D9B.C9.M0..18`, ~100 certs/module, plus 1 dispatcher `K4D9B.Can9`).
2. **Hidden Gap #2 — `HamCert` (`K4D10Y.H8`, 690 modules) Is Completely Unnecessary [VERIFIED]:**
   `K4D10Y` and `K4D10Z` are not symlinked in `k4d9/lean_probe/src/`. Crucially:
   - `(0,7)` closes via `LadderSC` ($U_c(15) = 42$) without `HamCert` (§4.1).
   - `(1,6)` `8+6` cut-split ($e(A) + e(B) \ge 34$ with cut-vertex $s$, $\deg(s) = d_A(s) + d_B(s) \le 9$, $A_0 = A \setminus \{s\}$ on 7v, $B_0 = B \setminus \{s\}$ on 5v): even **without** $U(8) \le 19$ (using only `K7C` $e(A_0) \le 17$ and $e(B_0) \le 10$), we immediately get $e(A_0) + e(B_0) \ge 34 - 9 = 25$, hence $e(B_0) \ge 8$ and $e(A_0) \ge 15$. If $e(B_0) \ge 9$, then $B_0 \supseteq K_5 - e$ and $e(A_0) \ge 15 > 12 = \mathrm{ex}(7, K_3)$ gives $K_3$ by Mantel; if $e(B_0) = 8$, then $e(A_0) = 17$ on 7v ($\le 4$ missing edges $\implies K_5 - e$ by deleting a vertex of non-degree $\ge 2$ then one of non-degree $\ge 1$) and $e(B_0) = 8 > 6 = \mathrm{ex}(5, K_3)$ gives $K_3$. **Thus `K5mK3` kills `8+6` with ZERO `HamCert`!** [VERIFIED]
   - Similarly, no other partition in `(1,6)` or `(2,5)` needs $U(8) \le 19$: `[4,2]` has $U_c(9) + U_c(5) = 23 + 10 = 33 < 34$, `[4]` 9v has $U_c(9) = 23 < 25$, and `[5]` 10v ($e \ge 25$) routes straight into `Bank10` (which classifies all 10v graphs with $e \ge 22$ and proves none has $e \ge 26$).
   - *(Bonus verification: if `U(8) ≤ 19` were ever desired later, `K4D9Z` `trees9.pkl` has **0** survivors with an isolated vertex and $e \ge 20$, so already-built `K4D9Z` gives $U(8) \le 19$ in ~20 lines without `K4D10Y.H8`!)* [VERIFIED]

### 5.3 B3 Bridge List — Item-by-Item Specification [VERIFIED]

Below is every item from `DESIGN_REST.md` §2 and `BUILD_PLAN_K4D9.md` (B3 + L2 errata), specifying its exact statement, existing pieces reused, and `TwoK4`/`K5mK3` impact.

| # | B3 Item | Exact Statement to Prove | Reuses Existing | Does `TwoK4` / `K5mK3` Remove or Shorten It? |
|---:|---|---|---|---|
| **1** | **`K5mK3` & Turán/Mantel helpers** (`K4D9B.PureMath`) | (a) `k5m_k3`: `SC G C → ¬ cycleGraph 8 ⊑ G →` disjoint $A$ (5v, $\ge 9$ $C$-edges) and $B$ (3v, $K_3$ in $C$) $\implies \bot$. (b) `turan_k3` (Mantel on $n \in \{5,6,7\}$: $e > 6, 9, 12 \implies K_3$) and `turan_k4_7` ($7\text{v}, e \ge 17 \implies K_4$). (c) `k5m_of_dense`: 5v $e \ge 9$ ($\le 1$ missing edge), 6v $e \ge 13$ ($\le 2$ missing edges $\implies$ delete a vertex of non-degree $\ge 1$), or 7v $e \ge 17$ ($\le 4$ missing edges $\implies$ delete a vertex of non-degree $\ge 2$ to reach 6v $e \ge 13$) all contain $K_5 - e$. | `K4D9B.SCCut.sc_cut`, `K4D9R.TwoK4.two_k4` | **NEW enabler** (~100 lines total): replaces bespoke `SC-cut` path-chases across Items 7–8 and `DeltaLe3`. |
| **2** | **Normalisation `Norm9`** (`K4D9Z.Norm`) | Port `K4D10Z.Norm` (230 lines) to import `K4D9Z.Root` (identical `geB`, `Pp`, `Pm`, 2-level individualisation on 9v) + bridge `hsum : 38 ≤ degsum g` (from `e(C[Q]) ≥ 19`) and `nod7` (from `hsp : ∀ K, |K|=7 → |inK C K| ≤ 17`, proving `ec7f (gl H e) c ≤ 17`). | Verbatim port of `K4D10Z.Norm` + `K4D9Z.Chk`/`Root` | **No** — needed to enter `K4D9Z.Roots`. |
| **3** | **Stage-2 9v Canonicalisation** (`K4D9B.C9.M0..18` + `Can9`) | **Hidden Gap #1:** For each of the 1,858 labelled survivors $s \in \text{SV}(d_0, k_1, k_2)$ of `K4D9Z.Surv`, prove `∃ k < 397, ∃ p, isoB 9 s (bank9 k) p = true` (`by decide +kernel`, ~100/module → 19 modules + 1 dispatcher `Can9`). | `K4D9Z.Surv`, `K4D9Z.Roots`, `K4D9B.Att.isoB` | **No** — only 10/397 of `bank9` have `TwoK4`; needed to link `K4D9Z.Roots` to `K4D9B.S9`/`A9`. |
| **4** | **Attachment Soundness `AttSound`** (`K4D9B.AttSound`) | Complete soundness for all 4 constructors of `K4D9B.Att.AC`: (a) `.c8` (done: `c8B_sound`), (b) `.deg` (done: `attDeg_sound`), (c) **NEW `.d7`**: `ec7 (child n P Nb) s ≥ 18 →` violates 7-sparsity `hsp`, (d) **NEW `.iso`**: `isoB m A T p = true →` transports `g = has A` along bijection `p` to `g' = has T`, (e) **NEW `child_exact`**: if `g` on `0..n` extends `has P` on `0..n-1` with vertex `n` having sorted neighbour list `Nb`, then `∀ x y < n+1, g x y = has (child n P Nb) x y` (hence `Inv g (child n P Nb) 0`). | `K4D9B.Att`, `K4D9B.AttDeg`, `K4D10S.ChordSound` | **No** (~120 lines total). |
| **5** | **`DeltaLe3` (Min-Degree $\le 3$ for $n \in \{9,10,11\}$)** (`K4D9B.DeltaLe3`) | For any $n \in \{9,10,11\}$, `SC G C`, `¬ cycleGraph 8 ⊑ G`, `|Q| = n`, `∃ v ∈ Q, deg_{C[Q]}(v) ≤ 3`. Proof by cases on `C[Q]`: (a) 2-connected $\delta \ge 4 \implies \bot$ by `K4D9S.SCCycBridge.sc_no_2conn_mindeg4`; (b) disconnected $\delta \ge 4$: $n=9$ impossible ($5+5>9$), $n=10$ is $K_5 \sqcup K_5$ (`TwoK4`), $n=11$ is $6\text{v}(\delta \ge 4) \sqcup K_5$ (`K5mK3` + Mantel, handles octahedron $K_{2,2,2} \sqcup K_5$!); (c) cut-vertex $v$, $Q \setminus \{v\} = A_0 \sqcup B_0$ with $\delta(A_0), \delta(B_0) \ge 3$: `(4,4)` is $K_4 \sqcup K_4$ (`TwoK4`); `(4,5)` & `(5,5)` use 10-line hand lemma `p4_of_5v_mindeg3` + `sc_cut` ($P_4 + P_4$); `(4,6)` uses 15-line hand lemma `p4_or_p5_of_6v_mindeg3` (verified 19/19!) + `K_4` having both $P_3, P_4$ + `sc_cut` ($P_4+P_4$ or $P_3+P_5$). | `K4D9S.SCCycBridge`, `K4D9R.TwoK4`, `K4D9B.SCCut.sc_cut`, `K4D9B.PureMath` | **Shortened dramatically** by `TwoK4` + `K5mK3` + 25-line elementary `P4`/`P5` lemmas (1 hand module, ~100 lines, zero graph enumeration!). |
| **6** | **Attachment Exhaustiveness & Bank Dispatchers** (`K4D9B.D9.G0..19`, `Step9`, `D10.G0..9`, `Step10`, `Bank9/10/11`) | (a) `Bank9`: combines `Norm9` + `K4D9Z.Roots` + `Can9` + `K4D9B.S9.M0` (`scOK_sound`) $\implies$ every 9v dense-free $C_8$-free strong clique with $e \ge 19$ is isomorphic to one of the **384 `viable9`** reps. (b) `Step9` (`D9.G0..19`, 20 private-import group modules + 1 top module): for each of the 384 `viable9` parents, dispatches over all sorted `Nb ⊆ [0..8]` with `|Nb| ≤ 3` and `e + |Nb| ≥ 22` using ALREADY-BUILT `K4D9B.A9.M0..346` + `AttSound` $\implies$ lands in `bank10` (307). (c) `Bank10`: combines `DeltaLe3(10)` + `Bank9` + `Step9` + `K4D9B.S10.M0..6` (`scOK_sound`) $\implies$ every 10v $e \ge 22$ strong clique is isomorphic to one of the **141 `viable10`** reps (and if $e \ge 25$, uniquely `idx = 292`, `T10`!). (d) `Step10` (`D10.G0..9`, 10 private-import group modules + 1 top module): dispatches over `A10.M0..180` $\implies$ every 11v $e \ge 25$ strong clique lands in **`bank11` (155 reps)**, all having $e \le 26$! | All **1,331 built B0 modules** (`K4D9Z.*`, `K4D9B.A9/A10/S9/S10/S11.*`), `AttSound`, `SCB.scOK_sound`, `DeltaLe3` | **No** (reuses all B0 certificates verbatim). **Key bonus [VERIFIED]:** `Bank11` immediately proves **`U_sc(11) ≤ 26`** via 1-line `decide +kernel` on `bank11` (`max e = 26`), without even needing `S11`, `D.All`, or `Q.Q0..2`! |
| **7** | **Pure-Math Closures for `(1,6)`: `[3,3]`, `7+6`, `8+6`, `7+7` & $U_{\text{sc}}(13) \le 33$** (`K4D9B.Usc13`) | (a) **`[3,3]`** (two 7v comps, $e_1, e_2 = 17$): both have $K_4$ (Turán $\mathrm{ex}(7, K_4) = 16$) $\implies \bot$ by **`TwoK4`** (10 lines). (b) **`U_sc(12) ≤ 30`** (12v $e \ge 31$): by `SCCyc` + Dirac, either $\delta \le 3$ (delete $\to$ 11v $e \ge 28 > 26$, contradicting `U_sc(11) ≤ 26`), or disconnected (all splits have $U_c(a)+U_c(b) \le 30$, with `6+6` attaining $15+15=30$ and `11+1` using $U_{\text{sc}}(11) \le 26$), or cut-split: `11+2` uses $U_{\text{sc}}(11) + 1 = 27 < 31$, `10+3`/`9+4`/`8+5` give $\le 30$ by `LadderSC` ($20+10=30$), leaving **only `7+6`** ($A_0$ on 6v, $B_0$ on 5v, $e(A_0)+e(B_0) \ge 31 - 9 = 22$, with $e(A_0) \le 15, e(B_0) \le 10$): if $e(B_0) \ge 9$ then $B_0 \supseteq K_5-e$ and $e(A_0) \ge 12 > 9 = \mathrm{ex}(6, K_3) \implies$ **`K5mK3`**; if $e(B_0) \le 8$ then $e(A_0) \ge 14 \implies A_0 \supseteq K_5-e$ and $e(B_0) \ge 7 > 6 = \mathrm{ex}(5, K_3) \implies$ **`K5mK3`**. (c) **`U_sc(13) ≤ 33`** (13v $e \ge 34$): $\delta \le 3 \implies$ 12v $e \ge 31$ (done); disconnected $\le 32 < 34$ via `LadderSC` + `U_sc(12) ≤ 30`; cut-splits `12+2` ($U_{\text{sc}}(12)+1=31$), `11+3` ($U_{\text{sc}}(11)+3=29$), `10+4` ($32$), `9+5` ($33$) are all $< 34$, leaving **only `7+7`** ($e(A_0)+e(B_0) \ge 25$ on $6\text{v}+6\text{v} \implies$ WLOG $e(A_0) \ge 13 \implies K_5-e$ and $e(B_0) \ge 10 > 9 \implies K_3 \implies$ **`K5mK3`**) and **`8+6`** ($e(A_0)+e(B_0) \ge 25$ on $7\text{v}+5\text{v} \implies$ **`K5mK3`** as in §5.2). | `K4D9S.SCCycBridge`, `K4D9M.LadderSC`, `K4D9B.Bank11` (`U_sc(11)≤26`), `K4D9B.PureMath` | **MASSIVELY SIMPLIFIED!** `TwoK4` + `K5mK3` eliminate **100%** of the `7+6`, `8+6`, `7+7`, and `[3,3]` graph/path casework (and drop `HamCert`!). One ~150-line hand module! |
| **8** | **Pure-Math Closures for `(2,5)`: `[3,2]` and `[4,1]` (`part41`)** (`K4D9B.Part25`) | (a) **`[3,2]`** ($C$-comps $Q_1, Q_2$ with $|Q_1| \in \{6,7\}$, $|Q_2| \in \{4,5\}$ and $e_1 + e_2 \ge 25$): since $e_1 \le 17$ (K7C) and $e_2 \le 10$ ($K_5$), $|Q_2| = 5$ and $e_1 + e_2 \ge 25 \implies$ if $e_2 \ge 9$, $Q_2 \supseteq K_5 - e$ and $e_1 \ge 15 > 12 = \mathrm{ex}(7, K_3) \implies K_3 \implies$ **`K5mK3`**; if $e_2 = 8$, forced $e_1 = 17$ on 7v $\implies Q_1 \supseteq K_5 - e$ and $e_2 = 8 > 6 = \mathrm{ex}(5, K_3) \implies K_3 \implies$ **`K5mK3`**! (Verified 124/124 all, 123/123 conn!) (b) **`[4,1]` (`part41`)** ($|Q_1| \in \{8,9\}$, $|Q_2| \in \{2,3\}$, $e_1 + e_2 \ge 25$): forced $|Q_2|=3$ ($K_3$, $e_2=3$) and $e_1 \ge 22$ on 9v (since $U_c(8) = 20 < 22$). By `Bank9`, $Q_1$ is in `viable9` with $e \ge 22$ $\implies$ uniquely `idx = 379` ($K_3 \vee (I_6 + e)$), which contains a 5-vertex clique (`by decide +kernel` witness `[0,1,2,3,4]`!) $\implies$ **`K5mK3`** kills `[4,1]` in 5 lines! | `K4D9B.PureMath`, `K4D9B.Bank9` | **MASSIVELY SIMPLIFIED!** `K5mK3` kills **100%** of `[3,2]` (replacing 123 2-core `SC-cut` cases!) AND kills **`part41`** in 5 lines (replacing a dedicated 12v `SC-cut`/QH proof!). |
| **9** | **`e`-Embedding Bridge (`QH25` + `Deg9SatEdge`) & Counting** (`K4D9B.EmbQH`, `K4D9B.EmbDeg9`, `K4D9B.Close11`) | **Split into 2–3 modules** to stay well under `K4D10Z.Bridge`'s 903 MiB peak! (a) `K4D9B.EmbQH`: port the `gl`/`nb`/`FreeS`/`AdmS` bridge from `K4D10Z.Bridge` parametrized by `N ∈ {10, 11}` (`N ≤ 16`) and prove **`qh_cell25`**: for `|U| = 2`, `Q ⊆ V \ U` (`|Q| = N`, sole non-trivial component of `H - U`), if `qhOK N A R7 R6 w7 w6 a = true`, `ecount N A = e`, `2*a < 43 - [e > 25] - e`, and `C[Q]` embeds `A` (`g = has A`), then `C.card ≤ 42`. Every $x \in U$ satisfies `FreeS N g (nb e G x)`, so `n_x ≤ a`, and `¬ AdmS` forbids any external $C$-edge leaving $U \cup Q$; hence `|C| ≤ e(C[U]) + 2a + e ≤ 1 + 2a + e`, which for `e = 25` and `2a < 18` gives `2a ≤ 16` and `|C| ≤ 1 + 16 + 25 = 42`! (b) `K4D9B.EmbDeg9`: resolves **L2 errata** (`PLAN_K4D9_ERRATA.md` L2-I3): proves exact `g = has A` transfer (`ecount`/`degA`), proves `mask_disj : (S &&& (2^N - 1 - maskOf S9)) = S ↔ ∀ v ∈ S9, ¬ S.testBit v`, and combines `deg9_nbrs`/`deg9_noC`/`deg9_p7` (`K4D9B.SCCut`) with `deg9OK_sound` (`K4D9B.SCB`) to prove **`deg9_cell25 : C.card ≤ 42`**: since `h0 ~ h1` are both degree-9 inside $Q$, `deg9_noC` forbids EVERY $C$-edge outside $Q$ (in particular `e(C[U]) = 0` and no $C$-edge leaves $U \cup Q$), so `|C| ≤ 2a + e ≤ 42` for both $e = 25$ and $e = 26$. (c) `K4D9B.Close11`: dispatches `bank11` (155) across `S11.M0..4` (111 `SC-cut`), `D.All` (30 `Deg9`), and `Q.Q0..2` (14 `QH25`), and `bank10` `idx=292` to `T10.d292` / `q292`. | `K4D10Z.Bridge` (generic helpers), `K4D9B.SCCut`, `K4D9B.SCB`, `K4D9B.QH25`, `K4D9B.QHN`, `K4D9B.S11.M0..4`, `K4D9B.D.All`, `K4D9B.Q.Q0..2`, `K4D9B.T10` | **No** (required for the 30 `Deg9` + 8 `K5mK3`-surviving `QH25` + `T10` leaves). Splitting `EmbQH` and `EmbDeg9` keeps VmHWM ~600–750 MiB [CONJECTURE]. |
| **10** | **Cell Drivers `K4D9F.C16` and `K4D9F.C25`** | (a) `K4D9F.C16`: `openCell9_16 : OpenCell9 G C hC 1 6`. From `|U| = 1`, `C.card ≥ 43`, `n_0 ≤ 9`, get `e(H - U) ≥ 34`; partition case split on $T = 6$ using `LadderSC` (`[5,1] ≤ 33`, `[4,2] ≤ 33`, `[3,2,1] ≤ 30`, `[2,2,2] ≤ 30`, 12v `≤ 30` via `U_sc(12)`), `[3,3]` (`TwoK4`), and 13v (`U_sc(13) ≤ 33`). (b) `K4D9F.C25`: `openCell9_25 : OpenCell9 G C hC 2 5`. From `|U| = 2`, `C.card ≥ 43`, `e(G[U]) + n_0 + n_1 ≤ 18` (since `n_x + deg_U(x) ≤ 9 ⇒ 2 e(G[U]) + n_0 + n_1 ≤ 18 ⇒ e(G[U]) + n_0 + n_1 ≤ 18`), get `e(H - U) ≥ 25`; partition case split on $T = 5$ using `LadderSC` (`[3,1,1] ≤ 23`, `[2,2,1] ≤ 23`), `[3,2]` (`Part25`), `[4,1]` (`Part25`), 10v $e \ge 25$ (`Bank10` + `T10`), 11v $e \ge 25$ (`Bank11` + `Close11`). | `K4D9F.MainC`, `K4D9M.LadderSC`, `K4D9B.Usc13`, `K4D9B.Part25`, `K4D9B.Close11` | Cleanly splits **`(1,6)`** (does not depend on Item 8 or Item 9!) from **`(2,5)`** (+7–10 modules on top of `(1,6)`). |

### 5.4 Concrete Module Count Estimate for B3 (`(1,6)` + `(2,5)`) [CONJECTURE]

- **B3 Core (closes `(1,6)` completely, dropping 1 hypothesis):**
  - `K4D9B.PureMath` (1), `K4D9Z.Norm` (1), `K4D9B.C9.M0..18` + `Can9` (20), `K4D9B.AttSound` (1), `K4D9B.DeltaLe3` (1), `K4D9B.Bank9` (1), `K4D9B.D9.G0..19` + `Step9` (21), `K4D9B.Bank10` (1), `K4D9B.D10.G0..9` + `Step10` (11), `K4D9B.Bank11` (1), `K4D9B.Usc13` (1), `K4D9F.C16` (1), conditional-theorem drop wrapper (1) = **~62 modules** (range **60–72** depending on `D9`/`D10` group packing to keep private imports ≤ 25/module and VmHWM ≤ 800 MiB) [CONJECTURE].
- **B3 Delta for `(2,5)` (on top of `(1,6)`, dropping a 2nd hypothesis):**
  - `K4D9B.Part25` (1), `K4D9B.EmbQH` (1), `K4D9B.EmbDeg9` (1), `K4D9B.Close11` (1–2), `K4D9F.C25` (1), conditional-theorem drop wrapper (1) = **~6–8 additional modules** [CONJECTURE].
- **Total B3 (`(1,6)` + `(2,5)` combined):** **~68–80 new modules** (reusing all 1,331 built B0 modules + `(0,7)`'s `SCCycBridge`/`LadderSC`) [CONJECTURE].

---

## 6. Cell `(7,0)`: $\Delta = 9$ Survey, `TwoK4` Assessment, and Concrete Module Plan

### 6.1 Exact Census of `w70d`-Bad Vectors at $\Delta = 9$ & Power of `Cl9A` / `TwoK4` [VERIFIED]

We enumerated ALL 1,044 non-isomorphic 7-vertex graphs $F$ (non-edge graph of $G[U]$ on $U$, $|U| = 7$, $e(G[U]) = 21 - |F|$, $\operatorname{cap}_v = \min(9, 3 + d_F(v)) = 3 + d_F(v)$, $\text{need} = 43 - e(G[U]) + g = 22 + |F| + g$) in `survey_70.py` and `survey_70_trees.py` [VERIFIED]:

| $g = e(G[U]) - C_{\text{in}}$ | $F$-classes with `w70d`-bad | `w70d`-bad raw | `w70d`-bad `Aut(F)`-orbits | Closed by **`Cl9A` alone** (NO `ext7`, NO `K4P`!) | `Cl9A` OPEN | Has $K_3 \sqcup K_3$ in $G[U]$ (raw / orbits) |
|---:|---:|---:|---:|---|---:|---|
| `g = 0` | 79 | **791** | **273** | **791/791 raw, 273/273 orbits (100%)** | **0** | 101/791 (12.8%) / 28/273 (10.3%) |
| `g = 1` | 24 | **167** | **66** | **167/167 raw, 66/66 orbits (100%)** | **0** | 19/167 (11.4%) / 6/66 (9.1%) |
| `g = 2` | 9 | **26** | **15** | **26/26 raw, 15/15 orbits (100%)** | **0** | 2/26 (7.7%) / 1/15 (6.7%) |
| **Total `g=0..2`** | — | **984** | **354** | **984/984 raw, 354/354 orbits (100%)** | **0** | 122/984 (12.4%) / 35/354 (9.9%) |
| `exp05/orbits141.json` (post-`ext7+K4P`) | — | — | **141** (`g=0:114, 1:23, 2:4`) | **141/141 (100%)** *(already in `K4D9A.T.T0..1`)* | **0** | **26/141 (18.4%)** (`g=0:20, 1:5, 2:1`) |

**`Cl9A` rule breakdown on the 273 `g = 0` `w70d`-bad orbits [VERIFIED]:**
`K13P`: 96, `P3W`: 69, `P51e`: 50, `P50`: 28, `P52`: 14, `P54`: 12, `P51m`: 3, `P4E`: 1 (sum = 273, **0 OPEN**).

**Why `TwoK4` does NOT help `(7,0)` [VERIFIED]:**
1. $|U| = 7 < 8$, so two vertex-disjoint $K_4$'s cannot both lie in $U$.
2. Because $H - U$ is edgeless ($T = 0$), any $C$-$K_4$ must have $\ge 3$ vertices in $U$ and $\le 1$ vertex in $W = V \setminus U$. Thus two disjoint $C$-$K_4$'s require two disjoint $C$-triangles inside $U$ (hence $K_3 \sqcup K_3 \subseteq G[U]$) **plus** two distinct $W$-vertices each $C$-adjacent to all 3 vertices of its triangle.
3. Only **28/273 (10.3%)** of `w70d`-bad orbits at $g = 0$ (and **26/141 (18.4%)** of `orbits141.json`) even have $K_3 \sqcup K_3 \subseteq G[U]$ [VERIFIED]. Moreover, even when $K_3 \sqcup K_3 \subseteq G[U]$ (e.g., `F = 1208`, $G[U] = K_3 + K_3 + K_1$), the $n_u$ counts alone do **not** force a 3-way $C$-common-neighbor in $W$, nor that all 6 triangle edges belong to $C$ (not merely $G \setminus C$).
4. Meanwhile, `K4D9A.Close.cl9a_of` is **already proved**, completely $C_{\text{in}}$-free, and closes **100%** (791/791) of all `w70d`-bad vectors!

### 6.2 Why Porting `k4d10/w70d10/gen10.py` / `s7_try.py` Fails at $\Delta = 9$ [VERIFIED]

We benchmarked three bit-splitting tree designs on 21 labelled pairs (`survey_70.py`, `survey_70_trees.py`, `survey_70_part3.py`) [VERIFIED]:

| Architecture | Description | Measured Result at $\Delta = 9$ | Projected Lean Modules (at `K4D9X` `W_MODLIM=16`) |
|---|---|---|---|
| **A1a** (`w70lib10` verbatim, `BASE=3`, `cyc` only) | Weak $p$-split ($n_P \ge 4$, $n_X \le 3$) | `p=2`: 23 leaves (1 FAIL); `p=3`: 1,101 (130 FAIL); **`p=4`: 59,914 leaves (20,938 FAIL!)**; `p=5`: >150 s blowup | **>5,000–15,000+ (HARD NO-GO)** [CONJECTURE] |
| **A1b** (`w70lib10` `BASE=3` + `Cl9A` weak closers `P50/P54/P4E`) | Weak $p$-split with `Cl9A` | `p=2`: 16 leaves; `p=3`: 875 (106 rem); **`p=4`: aborted at >30,000 leaves (7,716 rem)** | **>3,000+ (NO-GO)** [CONJECTURE] |
| **A2** (`s7_try.py` direct bit-tree, O(7) exact antitone `mmin`) | Direct 21-pair bit split (`use_cl9a = False / True`) | **Both aborted at >15,000 leaves** (in 10.5 s / 14.6 s) | **>2,000–5,000+ (NO-GO)** [CONJECTURE] |
| **A3** (Exact `p5`-split: $n_P \ge 5$, $n_X \le 4$ + all 8 `Cl9A`) | Exact split at threshold 5 | **`p5 = 0` alone: 6,392 leaves** (370 s Python) before even reaching `p5 = 1..7` | **>1,500–4,000+ (NO-GO)** [CONJECTURE] |

**Root mathematical cause [VERIFIED]:** At $\Delta = 10$ (`BASE = 4`), $n_P \ge 5$ forces $r = \min(n) - 2 \ge 3$ on every $F$-edge inside $P$, so weight-8 cycles with 3 $F$-edges ($5+3=8$) fire immediately on $P$, pruning the 21-pair tree early. At $\Delta = 9$ (`BASE = 3`), $n_P \ge 4$ only forces $r = 2$, so **zero** 3-$F$ or 4-$F$ weight-8 cycles fire on the weak $n_P = 4$ abstraction; and without `p`-splitting, the 21-pair symmetry factor ($7! = 5,040$ labellings per graph $F$) causes exponential branching before `mmin` rises enough to fire `cyc` or `Cl9A`.

### 6.3 Breakthrough Architecture B: 7v Iso-Classification (`K4D9Q.Sound`) + `NTree` Bool Checker [VERIFIED]

Instead of branching over $2^{21} = 2,097,152$ labelled graphs, quotient out the $7! = 5,040$ symmetry **first** using the ALREADY-BUILT, ALREADY-PROVED `K4D9Q.Sound.level_step` machinery, and then run a tiny `decide +kernel` box-splitting tree (`NTree`) on each of the **1,043** non-empty canonical 7-vertex graphs $F$!

Crucial permutation-invariance observation [VERIFIED]:
- Neither `W70Closes (bI G u) n`, nor `Cl9A (bI G u) n`, nor `n_i ≤ 3 + d_F(i)`, nor `22 + |F| ≤ ∑ n_i` requires `n` to be antitone!
- Therefore, given ANY enumeration `u : Fin 7 → V` of $U$, once `K4D9Q.Sound.lv7` gives a bijection `σ : Bij σ 7` matching the non-edge graph `F` of `G[U]` to a canonical graph `L7[j]` (`j < 1044`), we simply re-index `u' := u ∘ σ` and `n' := n ∘ σ`. Both `W70Closes` and `Cl9A` hold for `(bOfF (L7[j]), n')` directly via `K4D10W.Graph.w70Closes_of_graph` and `K4D9A.Close.cl9a_of`!
- Moreover, using the **inequality** `22 + |F| ≤ ∑ n'_i` (derived from `C.card ≥ 43`, `C.card ≤ e(G[U]) + ∑ n_i = (21 - |F|) + ∑ n_i`) covers **all $g \ge 0$ simultaneously**! The sole empty graph `|F| = 0` ($G[U] = K_7$) is closed in 2 lines by `omega` ($\sum n_i \le 7 \cdot 3 = 21 < 22$).

**Verified exact measurements of Architecture B (`survey_70_trees.py`, `survey_70_part3.py`) [VERIFIED]:**

1. **Stage 1 — Classifying ALL 1,044 7-vertex graphs via `K4D9Q.Sound.level_step` (`cores = []`, `th = 0`, `Emax = 21`):**
   - `L1 (1) → L2 (2)`: 2 total masks, **2** non-rejected (min-degree)
   - `L2 (2) → L3 (4)`: 8 total masks, **5** non-rejected
   - `L3 (4) → L4 (11)`: 32 total masks, **16** non-rejected
   - `L4 (11) → L5 (34)`: 176 total masks, **70** non-rejected
   - `L5 (34) → L6 (156)`: 1,088 total masks, **348** non-rejected
   - `L6 (156) → L7 (1,044)`: 9,984 total masks, **2,690** non-rejected
   - **Total across all 6 levels:** **3,131 non-rejected masks** (208 total parents; NO core-checking, NO $C_8$-checking, pure `iso` lookup — lighter per parent than existing `K4D9Q.S7.C0..11`!). Generated in **0.19 s** [VERIFIED].

2. **Stage 2 — Exact `NTree` witness checker on ALL 1,043 non-empty 7-vertex graphs $F$ (`|F| ≥ 1`, `∑ n ≥ 22 + |F|`):**
   - `inductive NTree` has 11 constructors: `infeas`, `split (u c : Nat) (tL tR : NTree)`, `cyc (cyc eL : List Nat)`, and the 8 `Cl9A` constructors (`k13p`, `p3w`, `p50`, `p51e`, `p51m`, `p52`, `p54`, `p4e`) carrying explicit `Fin 7` vertex indices and `r` thresholds.
   - `checkNTree (g : List Nat) (need : Nat) (lo hi : List Nat) (t : NTree) : Bool` propagates `lo2[i] := max(lo[i], need - (∑ hi - hi[i]))` at every node (exact box propagation for `∑ n ≥ need`!), checks `∑ hi < need` or `lo2[i] > hi[i]` at `infeas`, branches `[lo2, hi[u:=c-1]]` vs `[lo2[u:=c], hi]` at `split`, and verifies the exact `W70Closes` / `Cl9A` leaf condition on `lo2` and `cap[v] = 3 + d_F(v)` at every leaf.
   - **Standalone verification (`survey_70_part3.py`):** Built explicit `NTree` witnesses for **all 1,043/1,043** graphs and re-verified **100%** via an exact mirror of `checkNTree` in **9.10 s** [VERIFIED]:
     - **Total leaves = 8,784** (**16,525** total tree nodes), **0 OPEN**, average **8.42 leaves/graph**, max **196 leaves** (at `|F| = 21`).
     - Distribution by `|F|`:
       - `|F| = 1..10` (521 graphs): 1,832 leaves (avg 3.5/graph)
       - `|F| = 11..14` (441 graphs): 3,163 leaves (avg 7.2/graph)
       - `|F| = 15..21` (81 graphs): 3,789 leaves (avg 46.8/graph; max 196 at `|F|=21`)
     - Rule breakdown (initial `survey_70_trees.py` run, 8,867 leaves): `cyc`: 6,890, `p54`: 1,138, `p50`: 323, `p51e`: 270, `p4e`: 140, `p52`: 49, `p51m`: 29, `k13p`: 17, `p3w`: 11 (uses **all 8** `Cl9A` rules + `W70Closes`, **zero** extra rules!).

### 6.4 Concrete Lean Module Plan for `(7,0)` (`K4D9W.*`)

Reuses `K4D9Q.Sound` (`level_step`, `level_one`, `Good`), `K4D9Q.Fast` (`extOKf`, `chunk_ok`), `K4D9A.Defs` (`Cl9A`, `capV`), `K4D9A.Close` (`cl9a_of`, `bI`, `nW_cap`), and `K4D10W.Graph.w70Closes_of_graph` (or 40-line copy) [VERIFIED]. Note that `K4D9A.T.T0`/`T1` and `Aut(F)` orbit transport are **not needed**!

| # | Modules | Purpose / Main Theorem | Count & Memory Est. [CONJECTURE] |
|---:|---|---|---|
| 1 | `K4D9W.D.Small`, `K4D9W.D.L7` | Canonical adjacency-mask lists `L1..L6` (208 graphs total in `D.Small`) and `L7` (1,044 graphs, ~35 KB in `D.L7`). | **2** (~250 MiB) |
| 2 | `K4D9W.S2.C0`..`S5.C0` (4), `S6.C0..1` (2), `S7.C0..15` (14–16) | `extOKf` certificates (`cores = []`, `th = 0`, `Emax = 21`) for `L1→L7` (3,131 masks total; ~170–190 masks/module in `S7`, matching `K4D9Q.S7.C0..11`). | **20–22** (~350–450 MiB) |
| 3 | `K4D9W.Lv` | Imports `K4D9Q.Fast`, `K4D9W.D.*`, `S2..S7.*` (privately via chunk lemmas). Proves **`lv7 : ∀ h, Sym h 7 → Irr h 7 → Good 7 [] L7 false h`** by 6 applications of `K4D9Q.Sound.level_step`. (Note: `cores = []` and `disc = false` make all non-class disjuncts of `Good` vacuously false except `C8`, which is also impossible on 7 vertices since `Bij' φ 8 7` is vacuous by pigeonhole!) | **1** (~500 MiB) |
| 4 | `K4D9W.NTreeChk` | Defines `inductive NTree`, `checkNTree`, and proves **`checkNTree_sound`**: for any `g` (`g.length = 7`), `b := bOfF g`, `n : Fin 7 → ℕ`, `(∀ i, n i ≤ capV b i)`, `22 + ecF g ≤ ∑ n`, `W70Closes b n`, `Cl9A b n`, `checkNTree g ... t = true → False`. (11 constructors, ~180 lines.) | **1** (~450 MiB) |
| 5 | `K4D9W.T.C0`..`C17` (16–20) | `decide +kernel` chunks verifying `checkNTree` on all 1,043 non-empty graphs of `L7` (8,784 leaves / 16,525 nodes total; packed at ~450–550 leaves/module, e.g., ~60 graphs/module for `|F| ≤ 14` and ~5–15 graphs/module for `|F| ≥ 15`). | **16–20** (~350–550 MiB) |
| 6 | `K4D9W.NTreeAll` | Private-import dispatcher over `K4D9W.T.C0..C17`: proves `∀ j < L7.length, ecF (L7.getD j []) ≥ 1 → ∃ t, checkNTree ... t = true`. | **1** (~500 MiB) |
| 7 | `K4D9F.C70` + drop wrapper | Bridges `OpenCell9 G C hC 7 0` → `u : Fin 7 → V` (arbitrary enumeration of $U$, no sorting needed!), `W := Finset.univ \ U`, `X i := extNbrs C U (u i)`, `hN := K4D9A.nW_cap`, `cl9a_of`, `w70Closes_of_graph`, `K4D9W.Lv.lv7` (re-indexing by `σ`), trivial `|F| = 0` case (`∑ n ≤ 21 < 22`), and `NTreeAll` + `checkNTree_sound` $\implies$ **`openCell9_70 : OpenCell9 G C hC 7 0`**. | **2** (~750–850 MiB) |

**Total estimate for `(7,0)` via Architecture B:** **43–49 tiny modules** (down from 1,000–3,000 in `BUILD_PLAN_K4D9.md` — a **~25–60× reduction**!) [CONJECTURE].

*(Subtlety verified for `K4D9W.Lv` [VERIFIED]: in `K4D9Q.Sound.Good 7 [] L7 false h`, the 4 disjuncts are (1) `c < [].length` [absurd], (2) `Bij' φ 8 7` [absurd by `Finset.card_image_of_injOn` on `Finset.range 8 → Finset.range 7`, 5-line lemma!], (3) `false = true` [absurd], (4) `∃ j < 1044, ∃ σ, Bij σ 7 ∧ adjR (L7[j]) = h ∘ σ` — exact iso-class witness! And `ec h 7 ≤ 21` is automatic since `Sym` + `Irr` on 7v has $\le \binom{7}{2} = 21$ edges.)*

---

## 7. Recommended Build Order (Cheapest Hypothesis Drop First) & Total Module Estimate

Currently `K4D9F.B8` has 8 open cells; `(6,1)` (`D7`), `(5,2)` (`D6`), `(3,4)` (`B7`), and `(4,3)` (`buildB1`/`buildL43`) are built or building (`DESIGN_REST.md` §1). That leaves the **4 cells** designed in §§4–6: `(0,7)`, `(7,0)`, `(1,6)`, and `(2,5)`.

Ranking strictly by **cheapest hypothesis drop first** (also respecting shared dependencies, since `(0,7)` supplies `SCCyc(9..15)` + `LadderSC` to B3, and `(1,6)` builds the B3 core that `(2,5)` finishes in ~7 modules):

| Order | Cell Dropped | Key Strategy & Reused Machinery | New Hand Modules | New Generated `decide +kernel` Modules | Total New Modules [CONJECTURE] | Cumulative Hypotheses Dropped |
|---:|---|---|---:|---:|---:|---:|
| **1** | **`(0,7)`** | `SCCyc(9..15)` (15 leaves, 379 forbs) + `LadderSC` ($U_c(15) = 42$, no `HamCert`, no $\Delta \le 9$). Supplies `SCCycBridge` + `LadderSC` to B3! | 4–5 | 1–2 (`SCCycCert`) | **5–7** | **1 / 4** |
| **2** | **`(7,0)`** | **Architecture B:** `K4D9Q.Sound.level_step` on all 1,044 7v graphs (3,131 masks) + `NTree` Bool checker calling `W70Closes` + ALREADY-BUILT `K4D9A.Close.cl9a_of` (8,784 leaves, 0 OPEN). No `ext7`, no `K4P`, no `Aut(F)`, no 21-bit explosion! | 5 | 38–44 (`D.*`, `S2..S7`, `T.C*`) | **43–49** | **2 / 4** |
| **3** | **`(1,6)`** *(B3 core)* | Reuses ALL 1,331 built B0 modules (`K4D9Z.*`, `K4D9B.A9/A10/S9/S10.*`) + `(0,7)`'s `SCCycBridge`/`LadderSC`. Adds Stage-2 9v `.iso` (`C9.M0..18`), `A9`/`A10` two-level dispatchers (`D9.G0..19`, `D10.G0..9`), `Norm9`, `AttSound`, `DeltaLe3`, `Bank9..11` (`U_sc(11) ≤ 26` directly from `max e(bank11) = 26`!), and `TwoK4`/`K5mK3` pure-math `Usc13` (`[3,3]`, `7+6`, `8+6`, `7+7`). | 10–11 | 50–61 (`C9.*`, `D9.*`, `D10.*`, dispatchers) | **60–72** | **3 / 4** |
| **4** | **`(2,5)`** *(B3 delta)* | On top of `(1,6)`: `Part25` (`[3,2]` + `[4,1]` via `K5mK3`), split `e`-embedding bridge (`EmbQH`, `EmbDeg9` fixing L2 errata), `Close11` (`S11.M0..4`, `D.All`, `Q.Q0..2`, `T10`), and `C25`. | 6–8 | 0 *(all leaf certs already in B0!)* | **6–8** | **4 / 4** |
| **TOTAL** | **All 4 remaining cells** | | **25–29** | **89–107** | **114–136** | **4 / 4** |

### Memory-Cap & Risk Notes [CONJECTURE]
- **Every single module stays well below the 1,000 MiB VmHWM cap:**
  - `(0,7)`: tiny (`≤ 700 MiB`).
  - `(7,0)` Architecture B: `S7.C*` mirrors `K4D9Q.S7.C0..11` (already proven safe at ~400 MiB) with lighter `cores = []`; `T.C*` runs pure linear tree traversal (`checkNTree`) with zero search (~400–550 MiB at 450–550 leaves/module).
  - B3 `(1,6)/(2,5)`: splitting `EmbQH` and `EmbDeg9` avoids `K4D10Z.Bridge`'s 903 MiB peak; two-level private-import dispatchers `D9.G0..19` / `D10.G0..9` keep each module's import fan-in $\le 25$ (well below `K4D9P`'s 90-import ceiling).
- **Highest-leverage first action:** Build **`(0,7)` (~6 modules)** immediately to drop 1 hypothesis and unlock `SCCycBridge`/`LadderSC`, then build **`(7,0)` Architecture B (~45 modules)** (replacing a projected 1,000–3,000-module bottleneck with ~45 tiny `decide +kernel` modules), followed by **`(1,6)` (~65 modules)** and **`(2,5)` (~7 modules)** back-to-back.
