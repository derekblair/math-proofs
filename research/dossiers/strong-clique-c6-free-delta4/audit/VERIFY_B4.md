# Independent Verification Report — STRC6 Part B ($\Delta = 4$: $C_6$-free, $\Delta \le 4 \implies \omega_S(G) \le 11$)

## Verdict: **PASS-WITH-CONDITIONS**

**Verified target**: Frozen snapshot [`STRC6/partB4_snapshot/`](file:///workspace/research/STRC6/partB4_snapshot/) ([`SHA256SUMS`](file:///workspace/research/STRC6/partB4_snapshot/SHA256SUMS), `102/102` entries verified `OK`, `sha256 = 5d9f61c91450f1325ff0ba281119483090c22bd9b1ef677ab361f37e89c5a5f1`).  
**Date**: 2026-11-28 PST  
**Method**: Full from-scratch Lean `v4.33.1` compilation of all 12 modules in an isolated scratch directory (`/tmp/strc6vb/`, deleted after verification; zero prebuilt `.olean` reuse), independent first-principles case-table re-derivation, dual byte-for-byte CNF regeneration (Lean `#eval` and independent Python), full `34/34` `cake_lpr_safe` re-verification, `D4T11` / $H_3$ sharpness check, all 5 tamper tests, and an independent SAT-free graph search over small $C_6$-free $\Delta \le 4$ graphs.

**Why `PASS-WITH-CONDITIONS` (zero soundness defects):**
1. **Formal, mathematical, and certificate soundness PASSES completely**: Every Lean proof compiles cleanly from scratch with standard axioms only (`[propext, Classical.choice, Quot.sound]`), no missing cases exist, all 35 CNFs match byte-for-byte on fresh Lean `#eval` and independent Python regeneration, all `34/34` LRATs re-verify `s VERIFIED UNSAT` under `cake_lpr_safe`, sharpness ($\omega_S(H_3) = 11$) is confirmed, and all 5 tamper tests fail as required.
2. **Condition C1 (Modified L149 derivative disclosure)**: The 5 `l149/*.lean` files used (`partB4_snapshot/l149/`) are **not unmodified copies** of [`/workspace/research/L149/`](file:///workspace/research/L149/) — their SHA-256 hashes differ from `/workspace/research/L149/` due to targeted Mathlib imports (3 files) and kernel-checked `_inv` / `_base` wrapper generalizations (2 files: `Reduction6.lean`, `Soundness.lean`). While every modified line was manually audited and compiled from scratch with standard axioms only (zero soundness impact), claims must describe them as minimal audited modifications of `L149` rather than unmodified `L149` files (see Finding F1).
3. **Condition C2 (External UNSAT TCB disclosure)**: The Lean theorems are formally **conditional** on `hUNSAT`. Any statement of the unconditional bound $\omega_S(G) \le 11$ must explicitly state the external trusted computing base: Lean `v4.33.1` kernel + `[propext, Classical.choice, Quot.sound]` + Lean `#eval` DIMACS serializer ([`EmitC6.lean`](file:///workspace/research/STRC6/partB4_snapshot/EmitC6.lean), cross-checked byte-for-byte by independent Python) + `cake_lpr` (`/workspace/tools/cake_lpr/cake_lpr.bin`, assembly verified against [`cake_lpr.sha256`](file:///workspace/tools/cake_lpr/cake_lpr.sha256)) verifying all 34 binary LRAT certificates.

---

## 1. Statement Fidelity & Correspondence Table

### 1.1 Main Theorems

| Claimed Result | Exact Lean Statement (`file:line`) | Quantification & Notes |
|---|---|---|
| **Main bound (Mathlib formulation)**: Every finite simple $C_6$-free graph $G$ with $\Delta(G) \le 4$ has $\omega_S(G) \le 11$ (conditional on UNSAT of the 34 `cutsD4List` CNFs) | `Erdos149.c6free_strong_clique_bound_deg4_mathlib` ([`SoundnessC6.lean:209-226`](file:///workspace/research/STRC6/partB4_snapshot/SoundnessC6.lean#L209-L226)):<br>`(hUNSAT : ∀ p ∈ cutsD4List, ∀ σ : ℕ → Bool, evalCNF σ (cnfC6 p.1 p.2.1 4 12 p.2.2) = false) → ∀ {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], G.maxDegree ≤ 4 → (¬ ∃ u (p : G.Walk u u), p.IsCycle ∧ p.length = 6) → ∀ (C : Finset (Sym2 (Fin N))), (∀ e ∈ C, e ∈ G.edgeSet) → (∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ he₁ he₂, G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) → C.card ≤ 11` | Quantifies over **all** `N : ℕ` (`SimpleGraph (Fin N)`), including `N = 0`, with no hidden upper bound on graph size. Mathematically equivalent to arbitrary finite vertex types `{V : Type*} [Fintype V]` via `Fintype.equivFin V` (Finding F6). |
| **Main bound (`Erdos149` / `C6Free` formulation)**: No finite simple $C_6$-free graph with $\Delta(G) \le 4$ has a strong clique of size $\ge 12$ (conditional on `hUNSAT`) | `Erdos149.c6free_strong_clique_deg4_conditional` ([`SoundnessC6.lean:195-204`](file:///workspace/research/STRC6/partB4_snapshot/SoundnessC6.lean#L195-L204)):<br>`(hUNSAT : ∀ p ∈ cutsD4List, ∀ σ : ℕ → Bool, evalCNF σ (cnfC6 p.1 p.2.1 4 12 p.2.2) = false) → ∀ {N : ℕ} (G : SimpleGraph (Fin N)), Erdos149.MaxDegreeLe G 4 → ∀ (C : Finset (Sym2 (Fin N))), Erdos149.IsStrongClique G C 12 → C6Free G → False` | Same universal quantification over all `N : ℕ`. |
| **Reduction-to-SAT theorem (unconditional in Lean)**: Any $C_6$-free $\Delta \le 4$ counterexample with $|C| \ge 12$ satisfies at least one of the 34 `cnfC6` formulas in `cutsD4List` | `Erdos149.c6free_4_12_implies_cases_sat` ([`SoundnessC6.lean:164-189`](file:///workspace/research/STRC6/partB4_snapshot/SoundnessC6.lean#L164-L189)):<br>`∀ {N : ℕ} (G : SimpleGraph (Fin N)), Erdos149.MaxDegreeLe G 4 → ∀ C, Erdos149.IsStrongClique G C 12 → C6Free G → ∃ p ∈ cutsD4List, ∃ σ, evalCNF σ (cnfC6 p.1 p.2.1 4 12 p.2.2) = true` | Purely internal to Lean; zero external dependencies. |
| **Hereditary structural reduction** | `Erdos149.strong_clique_reduction6_c6` ([`ReductionC6.lean:40-50`](file:///workspace/research/STRC6/partB4_snapshot/ReductionC6.lean#L40-L50)) | Reduces any `(N, G, C)` with `1 ≤ T`, `MaxDegreeLe G Δ`, `IsStrongClique G C T`, `C6Free G` to `Nonempty (ReducedWitnessC6 Δ T)`. |
| **Exact 34-case bound for $\Delta = 4, T = 12$** | `Erdos149.lemma4_bounds_4_12` ([`CasesC6.lean:43-114`](file:///workspace/research/STRC6/partB4_snapshot/CasesC6.lean#L43-L114)) + `Erdos149.casesD4_length` ([`CasesC6.lean:22`](file:///workspace/research/STRC6/partB4_snapshot/CasesC6.lean#L22)) + `Erdos149.casesD4_covered` ([`SoundnessC6.lean:150-158`](file:///workspace/research/STRC6/partB4_snapshot/SoundnessC6.lean#L150-L158)) | Proves every `ReducedWitness 4 12` has `(w.n', w.r₀) ∈ casesD4`, `casesD4.length = 34`, and every cell is in `cutsD4List`. |
| **DIMACS literal-bound validity for all 34 CNFs** | `Erdos149.cnfC6_valid` ([`SoundnessC6.lean:121-129`](file:///workspace/research/STRC6/partB4_snapshot/SoundnessC6.lean#L121-L129)) + `Erdos149.cutsD4_dimacs_valid` ([`SoundnessC6.lean:135-142`](file:///workspace/research/STRC6/partB4_snapshot/SoundnessC6.lean#L135-L142)) | Proves every literal `l` in all 34 `cnfC6` instances satisfies `1 ≤ l.natAbs ≤ cnfC6NumVars n r0 4 12` (no zero literals, no out-of-range variables). |
| **Sharpness witness ($\omega_S(H_3) = 11$, $C_6$-free, $\Delta = 4$)** | `STRC6.conj7_false_mathlib` at `k = 3` ([`HkBridge.lean:315-326`](file:///workspace/research/STRC6/partB4_snapshot/HkBridge.lean#L315-L326)); `STRC6.hk3_*` ([`HkDisproof.lean`](file:///workspace/research/STRC6/partB4_snapshot/HkDisproof.lean)) | `HkDisproof.lean` and `HkBridge.lean` in `partB4_snapshot/` are byte-identical (`sha256` match) to [`STRC6/partA_snapshot/`](file:///workspace/research/STRC6/partA_snapshot/SHA256SUMS). |

### 1.2 Definition Equivalence Audit (Part B4 vs Part A vs Mathlib)

| Concept | Part B4 (`Erdos149` / `ReductionC6`) | Part A (`STRC6` / `HkDisproof`) | Mathlib (`HkBridge` / `SoundnessC6`) | Verified Bridge |
|---|---|---|---|---|
| **Simple finite graph** | `SimpleGraph (Fin N)` (`N : ℕ`, symmetric & irreflexive) | `SimpleGraph (Fin n)` | `SimpleGraph (Fin N)` (Mathlib `SimpleGraph`) | Identical type. |
| **Strong adjacency** | `Erdos149.StrongAdj` ([`l149/Reduction.lean:43-44`](file:///workspace/research/STRC6/partB4_snapshot/l149/Reduction.lean#L43-L44)): `∃ a b, a ∈ e₁ ∧ b ∈ e₂ ∧ (a = b ∨ G.Adj a b)` | `STRC6.StrongAdj` ([`HkDisproof.lean:29-30`](file:///workspace/research/STRC6/partB4_snapshot/HkDisproof.lean#L29-L30)): identical formula | `G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2` | `STRC6.strongAdj_iff_lineGraph_edist_le_two` ([`HkBridge.lean:73-141`](file:///workspace/research/STRC6/partB4_snapshot/HkBridge.lean#L73-L141)), full `↔`. |
| **Strong clique ($\ge T$)** | `Erdos149.IsStrongClique` ([`l149/Reduction.lean:47-50`](file:///workspace/research/STRC6/partB4_snapshot/l149/Reduction.lean#L47-L50)): `T ≤ C.card ∧ (∀ e ∈ C, e ∈ G.edgeSet) ∧ (∀ e₁ ∈ C, ∀ e₂ ∈ C, StrongAdj G e₁ e₂)` | `STRC6.IsStrongClique` ([`HkDisproof.lean:34-37`](file:///workspace/research/STRC6/partB4_snapshot/HkDisproof.lean#L34-L37)): `C.val` + `∃ a b, e = s(a,b) ∧ G.Adj a b` | `STRC6.IsStrongCliqueMathlib` ([`HkBridge.lean:144-149`](file:///workspace/research/STRC6/partB4_snapshot/HkBridge.lean#L144-L149)): `T ≤ C.card ∧ (∀ e ∈ C, e ∈ G.edgeSet) ∧ (∀ e₁, e₂ ∈ C, G.lineGraph.edist ≤ 2)` | `STRC6.isStrongClique_iff_mathlib` ([`HkBridge.lean:152-174`](file:///workspace/research/STRC6/partB4_snapshot/HkBridge.lean#L152-L174), full `↔`); `isStrongClique_strc6_to_erdos` & `isStrongCliqueMathlib_to_erdos` ([`ReductionC6.lean:70-82`](file:///workspace/research/STRC6/partB4_snapshot/ReductionC6.lean#L70-L82)). |
| **$C_6$-free (subgraph)** | `Erdos149.C6Free G := STRC6.CycleFree G 6` ([`ReductionC6.lean:15-16`](file:///workspace/research/STRC6/partB4_snapshot/ReductionC6.lean#L15-L16)) | `STRC6.CycleFree G 6 := ¬ HasCycle G 6` ([`HkDisproof.lean:49-55`](file:///workspace/research/STRC6/partB4_snapshot/HkDisproof.lean#L49-L55)): no injective `f : Fin 6 → V` with cyclic edges `G.Adj (f i) (f ((i+1)%6))` (chords permitted, i.e., **subgraph** $C_6$) | `¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6` (Mathlib `SimpleGraph.Walk.IsCycle`, subgraph $C_6$) | `Erdos149.c6Free_iff_no_walk_isCycle` ([`ReductionC6.lean:19-22`](file:///workspace/research/STRC6/partB4_snapshot/ReductionC6.lean#L19-L22)) via `STRC6.hasCycle_iff_exists_walk_isCycle` ([`HkBridge.lean:237-309`](file:///workspace/research/STRC6/partB4_snapshot/HkBridge.lean#L237-L309)), full `↔`. |
| **Max degree $\le 4$** | `Erdos149.MaxDegreeLe G 4 := ∀ v, G.degree v ≤ 4` ([`l149/Reduction.lean:53-54`](file:///workspace/research/STRC6/partB4_snapshot/l149/Reduction.lean#L53-L54)) | `STRC6.MaxDegreeLe G 4 := ∀ v, finDeg G v ≤ 4` ([`HkDisproof.lean:40-45`](file:///workspace/research/STRC6/partB4_snapshot/HkDisproof.lean#L40-L45)) | `G.maxDegree ≤ 4` (Mathlib `SimpleGraph.maxDegree`) | `STRC6.finDeg_eq_degree`, `maxDegreeLe_iff_forall_degree_le`, `maxDegreeLe_iff_maxDegree_le` ([`HkBridge.lean:28-57`](file:///workspace/research/STRC6/partB4_snapshot/HkBridge.lean#L28-L57), full `↔`); `maxDegreeLe_strc6_to_erdos` & `maxDegree_le_to_erdos` ([`ReductionC6.lean:53-67`](file:///workspace/research/STRC6/partB4_snapshot/ReductionC6.lean#L53-L67)). |

---

## 2. What Is Conditional, CNF Binding, and Independent Case-Table Re-Derivation

### 2.1 Exact Conditional Hypothesis & Binding to the 34 `cake_lpr` CNFs

Both main theorems take the explicit hypothesis:
```lean
hUNSAT : ∀ p ∈ cutsD4List, ∀ σ : ℕ → Bool,
  evalCNF σ (cnfC6 p.1 p.2.1 4 12 p.2.2) = false
```
Binding chain from `hUNSAT` to the 34 `cake_lpr`-verified files:
1. `cutsD4List` ([`CutsD4.lean:705-740`](file:///workspace/research/STRC6/partB4_snapshot/CutsD4.lean#L705-L740)) explicitly enumerates 34 triples `(n, r0, cuts_d4_n{n}_r{r0})` (`cutsD4List_length : cutsD4List.length = 34 := rfl`, totaling `2,235` core-pruned $C_6$ tuples).
2. `cutsD4List_valid` ([`CutsD4.lean:744-781`](file:///workspace/research/STRC6/partB4_snapshot/CutsD4.lean#L744-L781)) kernel-verifies that every 6-tuple in all 34 cut lists has 6 distinct vertices `< n` (`validC6Tuple n t = true`), and `c6CutClauses_sound` ([`SoundnessC6.lean:110-117`](file:///workspace/research/STRC6/partB4_snapshot/SoundnessC6.lean#L110-L117)) proves every such blocking clause evaluates to `true` under `baseAssign` of any `C6Free` graph.
3. `EmitC6.lean` ([`EmitC6.lean:26-30`](file:///workspace/research/STRC6/partB4_snapshot/EmitC6.lean#L26-L30)) iterates directly over `cutsD4List` and writes `cnfToDIMACS (cnfC6NumVars n r0 4 12) (cnfC6 n r0 4 12 cuts)` to `D4T12_n{n}_r{r0}.cnf`.
4. `cnfC6_valid` + `cutsD4_dimacs_valid` ([`SoundnessC6.lean:121-142`](file:///workspace/research/STRC6/partB4_snapshot/SoundnessC6.lean#L121-L142)) prove `1 ≤ |l| ≤ cnfC6NumVars n r0 4 12` for every literal in all 34 CNFs, ensuring no `0`-literal truncation and exact header variable bounds in DIMACS. Independent Python parsing additionally confirmed zero empty clauses in all 34 CNFs.
5. `hUNSAT` does not embed file hashes inside the Lean type; instead, the bridge from Lean's `cnfC6` term to disk is **content-bound** via `EmitC6.lean` (`#eval`), which we independently re-executed from a fresh Lean build AND independently reproduced byte-for-byte with a separate Python implementation (Section 3).

### 2.2 Independent First-Principles Re-Derivation of the 34-Case Table ($\Delta = 4, T = 12$)

Let $G$ be a finite simple $C_6$-free graph with $\Delta(G) \le 4$ and a strong clique $C \subseteq E(G)$ of size $|C| \ge 12$.
1. **Active-vertex restriction**: Induce on $V(C)$ ($n' = |V(C)|$). Maximum degree $\le 4$, $|C'| = |C| \ge 12$, every vertex lies on an edge of $C'$, and $C_6$-freeness is hereditary (`C6Free.induce`).
2. **Handshaking**: $24 \le 2|C'| \le 2|E(G')| = \sum_v \deg(v) \le 4n' \implies n' \ge 6$.
3. **Anchor edge $01 \in C'$**: Choose $01 \in C'$ minimizing $r_0 := |N(0) \cup N(1)|$. Since $0, 1 \in N(0) \cup N(1)$ and $\deg(0), \deg(1) \le 4$, we have $2 \le r_0 \le \min(n', 2\Delta) = \min(n', 8)$. Partition $V(G') = \{0, 1\} \sqcup S \sqcup O$ with $|S| = r_0 - 2$, $|O| = n' - r_0$, every $s \in S$ adjacent to $0$ or $1$, and no $o \in O$ adjacent to $0$ or $1$.
4. **Master Budget (Lemma 3)**: Every edge in $C'$ is strongly adjacent to $01$, so it meets $R_0 = \{0,1\} \cup S$. Double-counting incidences between $S$ and edges meeting $R_0$ gives $a_S + s_S + u + |C'| = \Delta(r_0 - 2) + 1 = 4(r_0 - 2) + 1$, where $a_S = |E(S)|$, $s_S = \sum_{s \in S} (4 - \deg(s))$, $u = |E(R_0) \setminus C'| \ge 0$.
   - Since $|C'| \ge 12$: $4(r_0 - 2) + 1 \ge 12 \implies r_0 \ge 5$.
   - Combined with $r_0 \le 8$: **exact $r_0$ range is $r_0 \in \{5, 6, 7, 8\}$** (zero values skipped).
   - Slack bound $a_S \le B := 4(r_0 - 2) + 1 - 12 = 4r_0 - 19$: $B = 1, 5, 9, 13$ for $r_0 = 5, 6, 7, 8$.
5. **Degree sum on $S$ (`lemma4_b_all_eq`)**: Counting incidences from $S$ to $\{0,1\}$, $S$, and $O$ yields $b_{\mathrm{all}} + 2a_S + s_S + k_{11} = (\Delta - 1)(r_0 - 2) = 3(r_0 - 2)$, hence $b_{\mathrm{all}} + 2a_S \le 3(r_0 - 2) \in \{9, 12, 15, 18\}$.
6. **2-Hop Bound on $|O|$ (Lemma 4)**: If $O \ne \emptyset$, pick $o_0 \in O$ minimizing $k = |N(o_0) \cap S| \ge 1$, and pick $s_0 \in S$ with $s_0 o_0 \in C'$. Let $x = |N(s_0) \cap S|$ and $y = |N(s_0) \cap O| \ge 1$. Since $s_0$ has a neighbor in $\{0,1\}$, $x + y \le 3 \implies x \le 2$, and $x \le a_S$. Every $o \in O \setminus O_{\mathrm{near}}$ has a clique edge $s o \in C'$ with $s \in S_1 := (N(s_0) \cap S) \cup ((N(o_0) \cap S) \setminus \{s_0\})$ ($|S_1| \le x + k - 1$), and each $s \in S_1$ has at most $\Delta - 2 = 2$ neighbors in $O \setminus O_{\mathrm{near}}$. Hence:
   $$k|O| \le b_{\mathrm{all}} \le 3(r_0 - 2) - 2a_S, \qquad |O| \le y + (4 - k) + 2(x + k - 1) = (x+y) + (x+k) + 2 \le 5 + x + k.$$
   Maximizing $|O|$ over integers $k \ge 1$, $0 \le a_S \le B$, $0 \le x \le \min(2, a_S)$:

| $r_0$ | $B = 4r_0 - 19$ | $b_{\mathrm{all}} + 2a_S \le$ | Case split on $k$ | $\max |O|$ | $n' \in [\max(r_0, 6),\; r_0 + \max |O|]$ | Count |
|---:|---:|---:|---|---:|---|---:|
| $5$ | $1$ | $9$ | $k=1$: $a_S=0 \Rightarrow |O| \le 6$; $a_S=1 \Rightarrow |O| \le \min(7,7)=7$. $k \ge 2$: $2|O| \le 9 \Rightarrow |O| \le 4$. | $7$ | $\{6, 7, 8, 9, 10, 11, 12\}$ | $7$ |
| $6$ | $5$ | $12$ | $k=1$: $|O| \le 6+x \le 8$ (attained at $a_S=x=2$). $k \ge 2$: $2|O| \le 12 \Rightarrow |O| \le 6$. | $8$ | $\{6, 7, 8, 9, 10, 11, 12, 13, 14\}$ | $9$ |
| $7$ | $9$ | $15$ | $k=1$: $|O| \le 6+x \le 8$. $k \ge 2$: $2|O| \le 15 \Rightarrow |O| \le 7$. | $8$ | $\{7, 8, 9, 10, 11, 12, 13, 14, 15\}$ | $9$ |
| $8$ | $13$ | $18$ | $k=1$: $|O| \le 8$. $k=2$: if $a_S \le 1$ then $x \le 1 \Rightarrow |O| \le 8$; if $a_S \ge 2$ then $2|O| \le 14 \Rightarrow |O| \le 7$. $k \ge 3$: $3|O| \le 18 \Rightarrow |O| \le 6$. | $8$ | $\{8, 9, 10, 11, 12, 13, 14, 15, 16\}$ | $9$ |
| **Total** | | | Note: $\Delta = 4$ is even, so no parity filter applies at $r_0 = 8$. | | **34 cells** | **34** |

This matches `casesD4` ([`CasesC6.lean:16-20`](file:///workspace/research/STRC6/partB4_snapshot/CasesC6.lean#L16-L20)) and `cutsD4List` ([`CutsD4.lean:705-740`](file:///workspace/research/STRC6/partB4_snapshot/CutsD4.lean#L705-L740)) identically, with zero missing cases.

---

## 3. Certificate Re-Verification & Sharpness / Non-Vacuity

### 3.1 Byte-for-Byte CNF Regeneration (Dual Independent Paths)
1. **Fresh Lean `#eval` regeneration**: After compiling all 12 Lean files from scratch in `/tmp/strc6vb/build/`, we ran a copy of [`EmitC6.lean`](file:///workspace/research/STRC6/partB4_snapshot/EmitC6.lean) with only `outDir` redirected to `/tmp/strc6vb/cnf_lean/`. All **35/35** emitted files (`34` `D4T12_n{n}_r{r0}.cnf` + `D4T11_n8_r5.cnf`) matched [`partB4_snapshot/d4/cnf/`](file:///workspace/research/STRC6/partB4_snapshot/d4/cnf/) **byte-for-byte**.
2. **Independent Python regeneration**: We parsed all 34 cut lists directly from [`partB4_snapshot/CutsD4.lean`](file:///workspace/research/STRC6/partB4_snapshot/CutsD4.lean) (cross-checked exact equality with [`d4/d4_cuts.json`](file:///workspace/research/STRC6/partB4_snapshot/d4/d4_cuts.json), `2,235` core cuts), implemented `cnfC6` independently from `CNF.lean`/`CNFC6.lean`, and verified **35/35 byte-for-byte equality** against both the Lean-emitted and snapshot CNFs, with every clause non-empty and every literal satisfying `1 ≤ |l| ≤ numVars`.
3. **Manifest consistency**: All 34 CNF hashes, 34 LRAT hashes, and `D4T11_n8_r5.cnf` hash in [`d4/cert_manifest.json`](file:///workspace/research/STRC6/partB4_snapshot/d4/cert_manifest.json) match [`partB4_snapshot/SHA256SUMS`](file:///workspace/research/STRC6/partB4_snapshot/SHA256SUMS) identically.

### 3.2 Full `cake_lpr_safe` Re-Check on All 34 Binary LRATs
Using `/workspace/tools/cake_lpr/cake_lpr_safe` (whose underlying `cake_lpr.S` / `Makefile` / `basis_ffi.c` passed `sha256sum -c cake_lpr.sha256`) under [`run_low.sh`](file:///workspace/research/STRC6/run_low.sh) (`need=4000`), we paired our **freshly Lean-regenerated CNFs** with the frozen LRATs in [`partB4_snapshot/d4/lrat/`](file:///workspace/research/STRC6/partB4_snapshot/d4/lrat/):
- **Result**: **34/34 `s VERIFIED UNSAT`** (`rc = 0` and stdout ending with `s VERIFIED UNSAT`), total verification wall time `6.92s`, total LRAT size `92,240,501` bytes (`87.97 MiB`).
- Largest certificate: `(n = 14, r0 = 8)` (`42,927,201` bytes, `3.496s` in `cake_lpr_safe`), followed by `(15, 8)` (`14,344,877` bytes, `0.758s`), `(13, 8)` (`12,882,526` bytes, `0.845s`), and `(13, 7)` (`10,691,290` bytes, `0.765s`).

### 3.3 Sharpness / Non-Vacuity (`D4T11` SAT Witness & $H_3$)
- **Direct CaDiCaL check on fresh Lean-emitted `D4T11_n8_r5.cnf`**: Returned `rc = 10` (`s SATISFIABLE`). Decoding edge variables `eVar` and clique variables `cVar` over `cpairs(8, 5)` produced an 8-vertex simple graph with `|E| = 11`, degree sequence `[1, 4, 4, 4, 4, 1, 2, 2]` ($\Delta = 4$), `C6_free = True` (exhaustive check over all 6-tuples), `|C| = 11`, `pairwise_strong = True`, and **isomorphic to $H_3$** (`Hk 3` from [`HkDisproof.lean`](file:///workspace/research/STRC6/partB4_snapshot/HkDisproof.lean#L165-L216)).
- **Audit of [`d4/d4t11_witness.json`](file:///workspace/research/STRC6/partB4_snapshot/d4/d4t11_witness.json)**: The 11 edges in `"edges"` define a genuine $C_6$-free, $\Delta = 4$ graph (`degs = [4, 1, 4, 4, 4, 2, 2, 1]`), **isomorphic to $H_3$**, whose 11 edges form a valid strong clique of size 11 and satisfy all 30 $C_6$ cuts of `cuts_d4_n8_r5`. However, `cegar_d4.py`'s `decode_graph` erroneously loops `c_var(n, u, v)` over all `0 ≤ u < v < n` instead of `cpairs(n, r0)` (`u < r0`), causing `"clique"` in `d4t11_witness.json` to list 14 pairs including 3 unconstrained non-edge pairs `(5, 6), (5, 7), (6, 7)` (Finding F4).

---

## 4. Proof Hygiene, Exact Axiom Set, and L149 Source Provenance

### 4.1 Static Hygiene Scan (All 12 Lean Files + `EmitC6.lean`)
Scanned all 12 compiled Lean modules (`CNF`, `Reduction`, `Reduction6`, `Lemmas6`, `Soundness`, `HkDisproof`, `HkBridge`, `ReductionC6`, `CasesC6`, `CNFC6`, `CutsD4`, `SoundnessC6`) plus `EmitC6.lean` for `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern`, `unsafe`, `partial`, `debug`, `set_option`, `local/scoped instance`, `macro`, `elab`, `@[csimp]`:
- **Zero** occurrences of `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern`, `unsafe`, `partial`, `debug`, custom macros/elabs, or soundness-weakening options.
- Only `set_option` present anywhere: `set_option Elab.async false` in [`HkDisproof.lean:21`](file:///workspace/research/STRC6/partB4_snapshot/HkDisproof.lean#L21) and [`HkBridge.lean:19`](file:///workspace/research/STRC6/partB4_snapshot/HkBridge.lean#L19) (disables async elaboration; zero effect on kernel checking).

### 4.2 Exact `#print axioms` Output (From Clean Scratch Build)

| Theorem | Exact Axioms Reported by Lean `v4.33.1` |
|---|---|
| `Erdos149.c6free_strong_clique_bound_deg4_mathlib` | `[propext, Classical.choice, Quot.sound]` |
| `Erdos149.c6free_strong_clique_deg4_conditional` | `[propext, Classical.choice, Quot.sound]` |
| `Erdos149.c6free_4_12_implies_cases_sat` | `[propext, Classical.choice, Quot.sound]` |
| `Erdos149.strong_clique_reduction6_c6` | `[propext, Classical.choice, Quot.sound]` |
| `Erdos149.lemma4_bounds_4_12` | `[propext, Classical.choice, Quot.sound]` |
| `Erdos149.cnfC6_valid` | `[propext, Classical.choice, Quot.sound]` |
| `Erdos149.c6CutClause_sound` / `c6CutClauses_sound` | `[propext, Classical.choice, Quot.sound]` |
| `Erdos149.c6Free_iff_no_walk_isCycle` | `[propext, Classical.choice, Quot.sound]` |
| `Erdos149.maxDegreeLe_strc6_to_erdos` / `maxDegree_le_to_erdos` | `[propext, Classical.choice, Quot.sound]` |
| `Erdos149.isStrongClique_strc6_to_erdos` / `isStrongCliqueMathlib_to_erdos` | `[propext, Classical.choice, Quot.sound]` |
| `STRC6.conj7_false_mathlib` | `[propext, Classical.choice, Quot.sound]` |
| `Erdos149.cutsD4_dimacs_valid` | `[propext, Quot.sound]` |
| `Erdos149.casesD4_covered` | `[propext, Quot.sound]` |
| `Erdos149.cutsD4List_valid` | `[propext]` |
| `Erdos149.casesD4_length` / `Erdos149.cutsD4List_length` | *(none — `does not depend on any axioms`)* |

### 4.3 L149 Source Provenance & Line-by-Line Diff Soundness Audit (`partB4_snapshot/l149/` vs `/workspace/research/L149/`)

The read-only originals in [`/workspace/research/L149/`](file:///workspace/research/L149/) are completely unmodified (all file mtimes `2026-11-26 01:31–03:41 PST`). All 5 copies in [`partB4_snapshot/l149/`](file:///workspace/research/STRC6/partB4_snapshot/l149/) differ from `/workspace/research/L149/` as audited hunk-by-hunk below:

| File | `/workspace/research/L149/` (mtime / SHA-256) | `partB4_snapshot/l149/` SHA-256 | Complete Hunk-by-Hunk Diff & Soundness Audit |
|---|---|---|---|
| `CNF.lean` | `2026-11-26 01:39:43 PST`<br>`4302512c335f89c716568096911391ab01b41b3a15439ff3e64fb326ca93a328` | `e7defebb7b452d3e38f5a3d78934d1d2eab1323c2acf8ff0fe3c67e186c7c4b3` | **1 hunk (line 22)**: `-import Mathlib.Tactic` → `+import Mathlib.Tactic.Ring`. Zero changes to `cnfGen`, counters, semantics, or proofs. **Sound.** |
| `Reduction.lean` | `2026-11-26 01:31:16 PST`<br>`2fdfd1efd8bfb881f3a8ef88539f929478b867391a17fd57e57c3cf0561d0fe8` | `e29dfb38560b731daf225aeb9fbf5c5f6d9b1d20471da91512e9a936af56a306` | **1 hunk (line 32)**: `-import Mathlib.Tactic` → `+import Mathlib.Tactic.Ring`. Zero changes to definitions, statements, or proofs. **Sound.** |
| `Lemmas6.lean` | `2026-11-26 03:41:58 PST`<br>`0c7ea84261be1b1576fd08eba16f0f29f228b48046a04c3ebe58e0baff417075` | `d849ccce496079da14fc9156de6b2258d0b015c70c1dbfcad9f0413d90a0610c` | **1 hunk (lines 18–20)**: adds `import Mathlib.Tactic.{Zify,Linarith,IntervalCases}` (replacing tactics previously pulled in transitively by `Mathlib.Tactic`). Zero changes to definitions or proofs. **Sound.** |
| `Reduction6.lean` | `2026-11-26 03:13:51 PST`<br>`7ef65ab95d9cad45554ebbbf6debfb70164ddbb9715f0c132b3a6d7ed551b6f6` | `f3ee8ad0d1e6b499e8d9f0ce0114c536c1f8edbc2e8fae7047a8aa3edb675493` | **3 hunks (lines 402–481, 498–825)**:<br>1. Generalizes `private lemma restrict_active6` → `lemma restrict_active6_inv`, adding `(P : ∀ {W : Type}, SimpleGraph W → Prop)`, heredity `hP_ind` under `H.induce (S : Set W)`, and `hPG : P G`, returning `P (activeGraph6 G C)` via `hP_ind (activeVerts6 C) hPG`. Restores `private lemma restrict_active6` as a specialization with `P := fun _ => True`. Narrows `{V : Type*}` → `{V : Type}` on both.<br>2. Generalizes `private theorem reduction6_from_active` → `theorem reduction6_from_active_inv`, adding `P`, isomorphism invariance `hP_comap` under `H.comap e.symm`, and `hPG₁ : P G₁`, returning `∃ w : ReducedWitness6 Δ T, P w.G'` via `hP_comap φ hPG₁` (since `w.G' = G₁.comap φ.symm`). Restores `private theorem reduction6_from_active` as a wrapper. Narrows `{V : Type*}` → `{V : Type}` on both.<br>3. Adds `theorem strong_clique_reduction6_inv` composing `restrict_active6_inv` and `reduction6_from_active_inv` on `G : SimpleGraph (Fin N)`. Public `strong_clique_reduction6` retains its exact original signature and proof.<br>**Sound** (no weakening of any invariant, zero edits to reduction logic, kernel-checked from scratch). |
| `Soundness.lean` | `2026-11-26 01:51:32 PST`<br>`74aa35b67e26fb05cd86bee1bce1bed294dc9bdad94fc9d63f9110009253ccd4` | `e58d706700fdcef78dbe4f8e345384d62bdef4350208b538ff7abdc379a759ce` | **2 hunks (lines 369–555, 1065–1169)**:<br>1. Generalizes `sort_reduced_witness` → `sort_reduced_witness_inv`, adding `(P : ∀ {W : Type}, SimpleGraph W → Prop)`, `hP : ∀ e : Equiv.Perm (Fin w.n'), P w.G' → P (w.G'.comap e)`, `hwP : P w.G'`, returning `∃ w' : SortedWitness Δ T, w'.n' = w.n' ∧ w'.r₀ = w.r₀ ∧ P w'.G'` via `(rfl, rfl, hP e hwP)` (since `transportWitness w e` preserves `n', r₀` and sets `G' := w.G'.comap e`). Restores `sort_reduced_witness` as a 2-line wrapper.<br>2. Generalizes `sorted_witness_sat_cnfGen` → `sorted_witness_sat_cnfGen_base`, exposing `hagree : ∀ v < baseTop w.n', σ v = baseAssign w.n' w.G' w.C' v` (already produced by `hchain` in the original proof and previously discarded). Restores `sorted_witness_sat_cnfGen` as a 2-line wrapper.<br>**Sound** (kernel-checked from scratch). |

#### Universe Restriction Audit (`{V : Type*}` → `{V : Type}` in `Reduction6.lean` / `Soundness.lean`)
- **Does it narrow the final theorem's quantification relative to original `L149`? No.** In the original `/workspace/research/L149/Reduction6.lean`, only the two `private` helper lemmas (`restrict_active6`, `reduction6_from_active`) were universe-polymorphic (`{V : Type*}`); the public theorem `strong_clique_reduction6` (and `L149/Reduction.lean`'s `strong_clique_reduction`, and `L149/Soundness.lean`'s `strong_clique_bound_deg5_conditional`) **already** quantified over `{N : ℕ} (G : SimpleGraph (Fin N))`, where `Fin N : Type` (`Type 0`). Similarly, `ReducedWitness Δ T` and `SortedWitness Δ T` already live in `Type 0` (`Fin w.n'`), so `P : ∀ {W : Type}, SimpleGraph W → Prop` in `Reduction6.lean` and `Soundness.lean` is never instantiated above `Type 0` (it is applied to `Fin N`, `activeVerts6 C : Type`, and `Fin n'`).
- **Is the restriction to `Type` (`SimpleGraph (Fin N)`) harmless mathematically? Yes, completely harmless.** Every finite simple graph `G : SimpleGraph V` on an arbitrary finite vertex type `V : Type u` (`[Fintype V]`) is isomorphic via `Fintype.equivFin V : Nonempty (V ≃ Fin (Fintype.card V))` to a graph on `Fin N : Type 0`, and `maxDegree`, subgraph `C_6`-freeness (`Walk.IsCycle` length 6), and strong-clique cardinality (`lineGraph.edist ≤ 2`) are isomorphism-invariant. Quantifying over all `N : ℕ` and `SimpleGraph (Fin N)` is therefore WLOG for all finite simple graphs.
- **How the claim should be worded** (see also Section 8):
  - *Lean-exact statement*: "For every $N \in \mathbb{N}$ and every simple graph $G$ on $\operatorname{Fin} N$ with `G.maxDegree ≤ 4` and no Mathlib `Walk.IsCycle` of length 6, every strong clique $C \subseteq E(G)$ (pairwise `G.lineGraph.edist ≤ 2`) satisfies `C.card ≤ 11`, conditional in Lean on `hUNSAT` over the 34 `cutsD4List` CNFs."
  - *Mathematical statement*: "Every finite simple $C_6$-free graph $G$ with $\Delta(G) \le 4$ satisfies $\omega_S(G) \le 11$ (sharp at $H_3$), proved in Lean over all `SimpleGraph (Fin N)` ($N \in \mathbb{N}$), which covers all finite simple graphs up to isomorphism (WLOG via `Fintype.equivFin`), together with 34 `cake_lpr`-verified LRAT refutations."

All 5 modified files in `partB4_snapshot/l149/` were compiled from scratch and kernel-checked cleanly in Lean `v4.33.1` with only `[propext, Classical.choice, Quot.sound]`.

---

## 5. Tamper Tests (All Executed on Isolated Copies in `/tmp/strc6vb/tamper/`)

| # | Tamper Applied | Expected | Observed Result | Status |
|---|---|---|---|---|
| **T1a** | Flip sign of first literal in base clause 50 of `D4T12_n8_r8.cnf`, run `cake_lpr_safe` with `D4T12_n8_r8.lrat` | Reject (no `s VERIFIED UNSAT`) | `stdout = ''`, `stderr`: `c Checking failed at line: 15. Reason: clause index has no reduction sequence: 1110` (`rc = 0`, no `s VERIFIED UNSAT`) | **PASS** (rejected) |
| **T1b** | Flip sign of first literal in last clause (a $C_6$ cut clause) of `D4T12_n8_r8.cnf`, run `cake_lpr_safe` | Reject (no `s VERIFIED UNSAT`) | `stdout = ''`, `stderr`: `c Checking failed at line: 382. Reason: clause not empty or singleton after reduction` (`rc = 0`, no `s VERIFIED UNSAT`) | **PASS** (rejected) |
| **T2** | Flip 1 bit at midpoint of binary `D4T12_n8_r8.lrat`, run `cake_lpr_safe` | Reject (no `s VERIFIED UNSAT`) | `stdout = ''`, `stderr`: `c Checking failed at line: 415. Reason: clause index has no reduction sequence: 1591` (`rc = 0`, no `s VERIFIED UNSAT`) | **PASS** (rejected) |
| **T3a** | Drop `(8, 8, cuts_d4_n8_r8)` from `cutsD4List` in `CutsD4.lean` (updating `cutsD4List_length` to `33`), recompile `SoundnessC6.lean` | Lean error | `rc = 1` at `SoundnessC6.lean:148:2`: `Tactic decide proved that the proposition (casesD4.all fun p => cutsD4List.any ...) = true is false` | **PASS** (rejected) |
| **T3b** | Drop `(8, 8)` from `casesD4` in `CasesC6.lean` (updating `casesD4_length` to `33`), recompile `CasesC6.lean` | Lean error | `rc = 1` at `CasesC6.lean:39:30`: `omega could not prove the goal` (fails `mem_casesD4_iff` / `lemma4_bounds_4_12`) | **PASS** (rejected) |
| **T4** | Change conclusion `C.card ≤ 11` → `C.card ≤ 10` in `c6free_strong_clique_bound_deg4_mathlib` (`SoundnessC6.lean`), recompile | Lean error | `rc = 1` at `SoundnessC6.lean:222:31`: `omega could not prove the goal` (cannot derive `12 ≤ C.card` from `¬ C.card ≤ 10`) | **PASS** (rejected) |
| **T5** | Replace proof body of `c6free_strong_clique_bound_deg4_mathlib` with `sorry`, recompile | `sorry` warning + `sorryAx` | `rc = 0`; warning `declaration uses 'sorry'`; `#print axioms` prints `[propext, sorryAx, Classical.choice, Quot.sound]` | **PASS** (`sorryAx` exposed) |

*Note on `cake_lpr` exit code*: As observed in T1a/T1b/T2, `cake_lpr` exits `0` even on failed proof checks; callers **must** require `s VERIFIED UNSAT` on `stdout` (which [`certify_d4.py:63`](file:///workspace/research/STRC6/partB4_snapshot/certify_d4.py#L63) properly enforces).

---

## 6. Independent Sanity Check (Outside the SAT Pipeline — Evidence Only)

Using a standalone pure-Python bitmask $C_6$ detector and exact Bron–Kerbosch solver for $\omega(L(G)^2)$ (zero SAT/Lean code shared):
1. **Exhaustive over ALL 1,253 non-isomorphic graphs on $0 \le n \le 7$** (`networkx.graph_atlas_g()`):
   - $n = 0..4$: `max ω_S = 0, 0, 1, 3, 6`.
   - $n = 5$: `34/34` valid ($\Delta \le 4$, $C_6$-free), `max ω_S = 10` ($K_5$).
   - $n = 6$: `92/156` valid, `max ω_S = 10`.
   - $n = 7$: `274/1044` valid, `max ω_S = 10`.
2. **Exhaustive augmentations of $H_3$**:
   - All $n = 8$ valid supergraphs of $H_3$: `2` graphs, `max ω_S = 11`.
   - All $n = 9$ 1-vertex augmentations of $H_3$ supergraphs: `10` graphs, `max ω_S = 11`.
   - All $n = 10$ 2-vertex + internal-edge augmentations of $H_3$: `80` graphs, `max ω_S = 11`.
3. **Random maximal + local hill-climbing search across $n = 8..16$** (`2,800` restarts, `58,800` valid $C_6$-free $\Delta \le 4$ graphs evaluated):
   - Attained `ω_S = 11` at every $n \in \{8, 9, \dots, 16\}$; **zero** graphs with `ω_S ≥ 12` found.

---

## 7. Findings Summary

| ID | Severity | Finding | Impact / Action |
|---|---|---|---|
| **F1** | **Medium** | **Modified L149 sources (including `{V : Type*}` → `{V : Type}` on internal helpers)**: All 5 files in [`partB4_snapshot/l149/`](file:///workspace/research/STRC6/partB4_snapshot/l149/) differ from the unmodified Nov 26 originals in `/workspace/research/L149/` (`CNF`, `Reduction`, `Lemmas6`: targeted imports; `Reduction6`, `Soundness`: `_inv`/`_base` wrappers + `{V : Type*}` → `{V : Type}` on internal helpers). | Zero soundness impact; does not narrow the final theorem relative to original `L149` (which already quantified over `SimpleGraph (Fin N)` in `Type 0`), and finite graphs are WLOG on `Fin N`. Disclose as minimal audited L149 derivatives rather than unmodified L149 files. |
| **F2** | **Condition / Info** | **External UNSAT TCB**: Lean theorems are conditional on `hUNSAT`, discharged externally via `#eval` DIMACS emission + `cake_lpr` on 34 binary LRATs. | Disclose full TCB whenever citing the unconditional $\omega_S(G) \le 11$ bound. |
| **F3** | **Low** | **Hardcoded live output path in [`EmitC6.lean:19`](file:///workspace/research/STRC6/partB4_snapshot/EmitC6.lean#L19)**: `let outDir := "/workspace/research/STRC6/d4/cnf"` overwrites live CNFs if run directly. | Parameterize or redirect `outDir` before re-running `EmitC6.lean`. |
| **F4** | **Low** | **Cosmetic witness bug in [`cegar_d4.py:199-200`](file:///workspace/research/STRC6/partB4_snapshot/cegar_d4.py#L199-L200) / [`d4/d4t11_witness.json`](file:///workspace/research/STRC6/partB4_snapshot/d4/d4t11_witness.json)**: `decode_graph` reads unconstrained `c_var(n, u, v)` for `u ≥ r0`, reporting 14 pairs in `"clique"` (3 non-edges `(5,6),(5,7),(6,7)`). | Zero effect on CNFs, Lean proofs, or UNSAT certificates. All 11 edges in `"edges"` form a valid strong clique of size 11 isomorphic to $H_3$. Filter `u < r0` in `decode_graph` if regenerated. |
| **F5** | **Info** | **Hash typos in [`partB4_snapshot/NOTES.md`](file:///workspace/research/STRC6/partB4_snapshot/NOTES.md) & mid-run snapshot amendment**: `NOTES.md:111` truncates `l149/CNF.lean`'s SHA-256 to 60 hex chars; `NOTES.md:119` misprints `CutsD4.lean` (`a13bc4b977d5006e...` vs `a13bc4b972b79006...`). Also, `partB4_snapshot/l149/` and its 10 `SHA256SUMS` lines were added to the snapshot at 02:53 PST (increasing `SHA256SUMS` from 92 to 102 entries); all 5 `.lean` hashes match the exact files audited and compiled from scratch, and all `102/102` entries pass `sha256sum -c`. | Rely on `SHA256SUMS` and `d4/cert_manifest.json` (both exact), not `NOTES.md`. |
| **F6** | **Info** | **`Fin N` quantification**: Top Lean theorems quantify over `{N : ℕ} (G : SimpleGraph (Fin N))` rather than polymorphic `{V : Type*} [Fintype V]`. | Mathematically equivalent for all finite simple graphs via `Fintype.equivFin V`; an optional corollary over `[Fintype V]` can be added in ~15 lines if desired. |

---

## 8. Exact Scope of What May Be Claimed & Full Axiom / TCB Set

- **Pure Lean 4 theorem (axioms strictly `[propext, Classical.choice, Quot.sound]`, zero external tools)**:
  - For every finite simple graph $G$ on `Fin N` (`∀ N : ℕ`) with `G.maxDegree ≤ 4`, no `SimpleGraph.Walk.IsCycle` of length 6, and strong clique $C \subseteq E(G)$ (every pair at `G.lineGraph.edist ≤ 2`): if every one of the 34 formulas `cnfC6 p.1 p.2.1 4 12 p.2.2` (`p ∈ cutsD4List`) is unsatisfiable (`∀ σ : ℕ → Bool, evalCNF σ ... = false`), then `C.card ≤ 11` (`Erdos149.c6free_strong_clique_bound_deg4_mathlib`).
- **Unconditional mathematical theorem (with external certified SAT refutation)**:
  - Every finite simple $C_6$-free graph $G$ with $\Delta(G) \le 4$ satisfies $\omega_S(G) \le 11$, and this bound is sharp ($\omega_S(H_3) = 11$, `STRC6.conj7_false_mathlib` at $k = 3$). Formally proved in Lean over all `SimpleGraph (Fin N)` (`N : ℕ`, `Type 0`), which covers all finite simple graphs up to isomorphism (WLOG via `Fintype.equivFin`), together with 34 `cake_lpr`-verified binary LRAT refutations.
  - **Full Trusted Computing Base (TCB)**:
    1. Lean `v4.33.1` kernel + Mathlib axioms `[propext, Classical.choice, Quot.sound]` (verified from scratch on all 12 modules, including the 5 audited minimal derivatives of `/workspace/research/L149/` in `partB4_snapshot/l149/`).
    2. Lean `#eval` DIMACS serialization (`EmitC6.lean`, cross-checked byte-for-byte by an independent Python implementation) together with Lean-proved literal-bound validity (`cnfC6_valid`, `cutsD4_dimacs_valid`).
    3. `cake_lpr` (`/workspace/tools/cake_lpr/cake_lpr.bin` / `cake_lpr_safe`, HOL4/CakeML-verified LRAT checker; `cake_lpr.S` hash matches `cake_lpr.sha256`), certifying all `34/34` binary LRAT proofs as `s VERIFIED UNSAT`.
- **Not claimed / out of scope**: $\Delta \ge 5$ bounds (e.g., `casesD5` in `CasesC6.lean` and `pilot_d5.py` are not part of the $\Delta = 4$ claim and have no `Δ = 5` soundness theorem or UNSAT certificates in this snapshot).

---

## 9. Reproduce Commands

All heavy Lean and `cake_lpr` commands route through [`/workspace/research/STRC6/run_low.sh`](file:///workspace/research/STRC6/run_low.sh), one process at a time, using temporary scratch `/tmp/strc6vb` (peak `43 MB`, deleted at end):

```bash
# 1. Verify frozen snapshot integrity (102/102 entries)
(cd /workspace/research/STRC6/partB4_snapshot && sha256sum -c SHA256SUMS)

# 2. Clean from-scratch Lean build of all 12 modules + CNF re-emission + axiom check
mkdir -p /tmp/strc6vb/build /tmp/strc6vb/cnf_lean
cp /workspace/research/STRC6/partB4_snapshot/l149/{CNF,Reduction,Reduction6,Lemmas6,Soundness}.lean /tmp/strc6vb/build/
cp /workspace/research/STRC6/partB4_snapshot/{HkDisproof,HkBridge,ReductionC6,CasesC6,CNFC6,CutsD4,SoundnessC6}.lean /tmp/strc6vb/build/
sed 's|let outDir := "/workspace/research/STRC6/d4/cnf"|let outDir := "/tmp/strc6vb/cnf_lean"|' \
  /workspace/research/STRC6/partB4_snapshot/EmitC6.lean > /tmp/strc6vb/build/VerifyEmit.lean

LP="$(cd /workspace/conjectures/formal-conjectures && lake env printenv LEAN_PATH):/tmp/strc6vb/build"
LEAN=/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
RL=/workspace/research/STRC6/run_low.sh

for mod in CNF Reduction Reduction6 Lemmas6 Soundness HkDisproof HkBridge ReductionC6 CasesC6 CNFC6 CutsD4 SoundnessC6; do
  $RL 3000 env LEAN_PATH="$LP" $LEAN -j1 -M 3000 -s 65536 -R /tmp/strc6vb/build \
    -o /tmp/strc6vb/build/$mod.olean /tmp/strc6vb/build/$mod.lean
done
$RL 3000 env LEAN_PATH="$LP" $LEAN -j1 -M 3000 -s 65536 -R /tmp/strc6vb/build /tmp/strc6vb/build/VerifyEmit.lean

# 3. Byte-for-byte comparison of all 35 regenerated CNFs vs snapshot
diff -rq /tmp/strc6vb/cnf_lean /workspace/research/STRC6/partB4_snapshot/d4/cnf

# 4. Re-verify all 34 binary LRAT certificates with cake_lpr_safe on freshly emitted CNFs
$RL 4000 bash -c 'set -e
  for cnf in /tmp/strc6vb/cnf_lean/D4T12_*.cnf; do
    base=$(basename "$cnf" .cnf)
    lrat="/workspace/research/STRC6/partB4_snapshot/d4/lrat/${base}.lrat"
    out=$(/workspace/tools/cake_lpr/cake_lpr_safe "$cnf" "$lrat")
    [[ "$out" == *"s VERIFIED UNSAT" ]] || { echo "FAIL $base: $out"; exit 1; }
  done
  echo "ALL 34/34 s VERIFIED UNSAT"'

# 5. Clean scratch
rm -rf /tmp/strc6vb
```
