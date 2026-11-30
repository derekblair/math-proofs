# Implementation Plan (PLAN ONLY): Lean 4 Formalization of the Corrected CCKP Lemma 4.3

- **Date:** 2026-11-28 (PST)
- **Role:** Independent planning session (PLAN ONLY, per [BRIEF_L43PLAN.md](file:///workspace/research/STRC6/BRIEF_L43PLAN.md); for Hydrogen build $\to$ fresh independent Neon verification).
- **Target Theorem:** **Corrected CCKP Lemma 4.3** ([Main_2020_3_22.tex:635-802](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex#L635-L802), `lem:matching`) and its complete self-contained dependency chain (`lem:matching:path` part 1, `obs:special`, `lem:path1`), incorporating **every repair** identified independently by [D2_AUDIT.md](file:///workspace/research/STRC6/D2_AUDIT.md) and [D2B_AUDIT.md](file:///workspace/research/STRC6/D2B_AUDIT.md) (Defects **L1**, **L2**, **L3**, and compressed steps **L4a–d**).
- **Strict Scope Boundary:** This plan covers **ONLY** the corrected CCKP Lemma 4.3 (Step 1 of [NEXT_STRC6.md §D.2](file:///workspace/research/STRC6/NEXT_STRC6.md#L228)) plus its Mathlib fidelity bridges and anti-vacuity / sharpness witnesses. Nothing downstream in Direction D (Steps 2–7: Tutte–Berge, $K_{k,k}$, Ore) is planned or claimed here until Lemma 4.3 is independently verified.
- **Self-Contained Mathlib Architecture:** All new Lean sources live in `/workspace/research/STRC6/cckp43/src/CCKP43/` and import **only** targeted Mathlib modules from the pinned Lean `v4.33.1` / `formal-conjectures` `.lake` environment — **zero imports** from `STRC6/*.lean`, `STRC6/l149/`, `STRC6/d5_lemmas/`, or `STRC6/d5_batch/`. All `.olean` files and scratch files live strictly under `/tmp/cckp43/`.
- **API & Probe Disclosure:** Every Mathlib definition and lemma cited below (`SimpleGraph.Walk`, `Walk.IsCycle`, `Walk.IsPath`, `Walk.cons_isCycle_iff`, `Walk.concat_isPath_iff`, `Walk.edges_concat`, `Walk.fst_mem_support_of_mem_edges`, `Walk.IsCycle.getVert_injOn'`, `Walk.IsCycle.three_le_length`, `SimpleGraph.lineGraph`, `SimpleGraph.lineGraph_adj_iff_exists`, `SimpleGraph.exists_walk_of_edist_ne_top`, `Walk.edist_le`, `SimpleGraph.Subgraph.IsMatching`, `Sym2.toFinset`, `Finset.one_lt_card`, `Finset.two_lt_card`, `List.IsChain`, `List.isChain_cons_cons`) was verified directly against the pinned source checkout at `/workspace/conjectures/formal-conjectures/.lake/packages/{mathlib,batteries}/`. Live Lean elaboration probes were skipped because `sched/memacct.py` reported `effective_free = -1471 MB` at planning time (per [BRIEF_L43PLAN.md:7](file:///workspace/research/STRC6/BRIEF_L43PLAN.md#L7)).

---

## 1. Exact Lean Statements, Hypotheses on $k$, and Scope Decision

### 1.1 Exact Hypotheses on $k$ (Justified Against Paper & Both Audits)

The exact hypothesis required by CCKP Lemma 4.3 (`Main_2020_3_22.tex:635-638`) is **`3 ≤ k`** (equivalently $|M| = 2k \ge 6$ in the positive form, and $C_{2k}$-freeness with $k \ge 3$ in the contrapositive bound $|M| \le 2k - 1$):

| Value of $k$ | Cycle $C_{2k}$ | Bound $\|M\| \le 2k - 1$ | Truth Status | Justification |
|---:|---|---:|---|---|
| $k \le 1$ | $C_0$ / $C_2$ | $\le -1$ / $\le 1$ | **False / vacuous** | Simple graphs have no cycles of length $< 3$ (`Walk.IsCycle.three_le_length`). |
| **$k = 2$** | $C_4$ | $\|M\| \le 3$ | **FALSE** | Explicit 8-vertex counterexample: an **$x_1$-special matching of size $4$** (`{x₁x₁', x₂x₂', x₃x₃', x₄x₄'}` with `x₁ ~ x₂, x₃, x₄` and triangle `{x₂', x₃', x₄'}`) is a matching and strong clique of size $4 = 2(2)$ whose only cycles are $C_3, C_5, C_6$ (no $C_4$!). Confirmed by [D2_AUDIT.md §1.2 & §1.4](file:///workspace/research/STRC6/D2_AUDIT.md#L123): `544 / 4,096` minimal size-4 strong-clique matchings are $C_4$-free. |
| **$k \ge 3$** | $C_{2k}$ ($2k \ge 6$) | $\|M\| \le 2k - 1$ | **TRUE & SHARP** | Proved by corrected CCKP Lemma 4.3 ([D2_AUDIT.md §1.3](file:///workspace/research/STRC6/D2_AUDIT.md#L152-L185), [D2B_AUDIT.md §1.1](file:///workspace/research/STRC6/D2B_AUDIT.md#L41-L81)). Where $k \ge 3$ is structurally essential: `obs:special (a)` requires $|M'| \ge 3$; Claim 4.4 Part 1 sets $|M'| = 2k - 3 \ge 3$; Claim 4.6 needs $|W(x)| \ge k \ge 3$ to extract a third vertex $w' \in W'(x) \setminus \{y', z'\}$ and $|M'| = 2k - 3 \ge 3$ (`L3`); the final step closes $C_{2k}$ with $2k \ge 6$. **Sharp for every $k \ge 3$:** hairy $K_{2k-1}$ (`K_{2k-1}` + $1$ pendant edge per vertex, on $4k - 2$ vertices) is $C_{2k}$-free and contains a strong-clique matching of size $2k - 1$ (the $2k - 1$ pendant edges). |

**Hypotheses NOT needed (intentionally omitted for maximal generality and clean Direction D plug-in):**
- No maximum degree bound $\Delta(G)$, no $\Delta(G) \ge 1$, no connectivity, no $E(H)$-minimality.
- No maximality assumption on the strong clique $C$ or on the matching $M$ ([D2_AUDIT.md §1.2](file:///workspace/research/STRC6/D2_AUDIT.md#L124), [D2B_AUDIT.md §1.0](file:///workspace/research/STRC6/D2B_AUDIT.md#L24)).
- No `Fintype V` or `[DecidableEq V]` constraint on the vertex type `V` in the core theorems: because `M : Finset (Sym2 V)` is finite, the entire proof runs inside the finite vertex set `MVerts M` of cardinality `2 * M.card`, using `open scoped Classical`. Specialization to `SimpleGraph (Fin N)` (matching [SoundnessC6_D5.lean](file:///workspace/research/STRC6/d5_batch/SoundnessC6_D5.lean#L101-L110)) and `[Fintype V]` is immediate.

---

### 1.2 Scope Comparison & Recommendation: `k = 3` Only First vs. All `k ≥ 3`

A structural inspection of CCKP Lemma 4.3 reveals a sharp asymmetry between `k = 3` and general `k ≥ 3`:
- **At `k = 3` (`|M| = 6`, $C_6$):** Claim 4.4 only ever asks for `(v, M')`-paths of length `2k - 4 = 2` (which uses **only** `obs:special (a)` — never `obs:special (b)` or `lem:path1`!); Claim 4.5 (`Main_2020_3_22.tex:704`) and Claim 4.6 Subcase 1 (`line 751`) each collapse to **one explicit 6-cycle**; Claim 4.6 Subcase 2 asks for a length-1 path `x - r`; and Lemma 2.1 reduces to a 3-vertex tournament.
- **At all `k ≥ 3` (`|M| = 2k`, $C_{2k}$):** Requires `obs:special (b)`, the L4a mate-lifting helper, Lemma 4.2 (`lem:path1`) + its 3-case Failure Corollary, general `(v, M')`-paths of lengths `2k - 4` and `2k - 5`, general Rédei's theorem, and gluing a path of arbitrary length to a 3- or 4-vertex closing tail.

| Criterion | Option A: `k = 3` only first | **Option B: All `k ≥ 3` directly (RECOMMENDED)** |
|---|---|---|
| **Estimated LOC** | `~950 – 1,250` LOC (3–4 files) | **`~1,700 – 2,050` LOC (7 files, each `≤ 380` LOC)** |
| **Comparison to proven box baseline** | Smaller than `d5_lemmas/` (`2,836` LOC) | **Still ~30% smaller than `d5_lemmas/` (`2,836` LOC, built in `36.4 s`, peak `2,200 MB` RSS in one Hydrogen session!)** |
| **Build time & peak RSS** | `~20 – 35 s`, `≤ 2.0 GB` | `~35 – 65 s`, `≤ 2.25 GB` (well inside `-M 3000` and `2.5 GB` warn) |
| **Engineering risk** | **Low** | **Low–Medium** — *if and only if* paths are represented as **`List V`** (`Nodup` + `List.IsChain G.Adj`) with ONE bridge `list_to_isCycle` to `Walk.IsCycle` (eliminating all dependent `Walk.copy`/`HEq` friction!) and `IsXSpecial` is **coordinate-free** |
| **Verification of audit repairs L1–L4** | Tests L1 & L2, **never exercises L3 (`k ≥ 4`), L4a, `obs:special (b)`, or `lem:path1`** | **Machine-checks EVERY SINGLE repair L1, L2, L3, L4a–d** from `D2_AUDIT` & `D2B_AUDIT` |
| **Rework for Direction D** | **High rework:** Claims 4.4–4.6 must be rewritten from scratch with general `(x, M)`-paths to unlock Direction D's all-$k \ge 3$ theorem | **Zero rework:** immediately settles Step 1 for BOTH $k = 3$ ($\Delta \ge 11/13$) AND all $k \ge 3$ ($\Delta \ge 2k^3 - 5k + 2$), matching `RESULT_A`'s all-$k \ge 3$ scope |

**Decision: PICK Option B — Prove ALL `k ≥ 3` directly in one clean, modular 7-file pass.**

**Reasons:**
1. **The `List V` + coordinate-free `IsXSpecial` + `list_to_isCycle` design removes the main Lean 4 risk of general $k$:** Every cycle-closing case in Claims 4.4–4.6 (16 glued cases + 14 explicit $C_6$ cases) becomes a uniform 4–8 line call to `glue_path_cycle` or `list_to_isCycle`, with **zero** dependent `SimpleGraph.Walk.copy` casts.
2. **Modest incremental cost (`+~750` LOC, `+~20 s` compile time) eliminates an entire second rewrite/verify cycle:** Total size (`~1,890` LOC across 7 files, max `~380` LOC/file) is comfortably below the already-verified `d5_lemmas/` build (`2,836` LOC).
3. **Full fidelity to both audits and Direction D:** Machine-checking `obs:special`, `lem:path1`, the L4a lifting helper, and the $k \ge 4$ branches of Claims 4.4–4.6 is the only way to certify that *every* gap flagged in `D2_AUDIT.md` and `D2B_AUDIT.md` is genuinely closed, and directly powers both the $C_6$-free and general-$C_{2k}$-free theorems in Direction D.

---

### 1.3 Exact Lean 4 Definitions and Exported Theorem Signatures

All core definitions and theorems live in `namespace CCKP43` (inside `STRC6/cckp43/src/CCKP43/`).

#### Core Definitions (`CCKP43/Defs.lean`)

```lean
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace CCKP43

open scoped Classical
open SimpleGraph

/-- Two edges `e₁, e₂ : Sym2 V` are strongly adjacent (distance ≤ 2 in `L(G)`):
    identical to `STRC6.StrongAdj` / `Erdos149.StrongAdj`. -/
def StrongAdj {V : Type*} (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ a b : V, a ∈ e₁ ∧ b ∈ e₂ ∧ (a = b ∨ G.Adj a b)

/-- A finite edge set `C : Finset (Sym2 V)` is a strong clique of `G`. -/
def IsStrongCliqueSet {V : Type*} (G : SimpleGraph V) (C : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ C, e ∈ G.edgeSet) ∧
  (∀ e₁ ∈ C, ∀ e₂ ∈ C, StrongAdj G e₁ e₂)

/-- A finite edge set `M : Finset (Sym2 V)` is an (ordinary) matching of `G`:
    every element is an edge of `G` (hence non-loop), and edges sharing a vertex are equal. -/
def IsMatchingSet {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂)

/-- Exact equivalence between `StrongAdj` and Mathlib's `SimpleGraph.lineGraph` `edist ≤ 2`. -/
theorem strongAdj_iff_lineGraph_edist_le_two {V : Type*} (G : SimpleGraph V)
    (e₁ e₂ : G.edgeSet) :
    StrongAdj G e₁.1 e₂.1 ↔ G.lineGraph.edist e₁ e₂ ≤ 2

/-- Bridge from Mathlib's `SimpleGraph.Subgraph.IsMatching` to `IsMatchingSet`. -/
theorem isMatchingSet_of_subgraph_isMatching {V : Type*} {G : SimpleGraph V}
    {S : G.Subgraph} (hS : S.IsMatching) {M : Finset (Sym2 V)}
    (hsub : ∀ e ∈ M, e ∈ S.edgeSet) :
    IsMatchingSet G M

/-- Converse bridge: any `IsMatchingSet G M` induces a `G.Subgraph` satisfying `Subgraph.IsMatching`
    with exact edge set `(M : Set (Sym2 V))`. -/
theorem exists_subgraph_isMatching_of_isMatchingSet {V : Type*} {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsMatchingSet G M) :
    ∃ S : G.Subgraph, S.IsMatching ∧ S.edgeSet = (M : Set (Sym2 V))

end CCKP43
```

#### Main Exported Theorems (`CCKP43/Claim46_Main.lean`)

```lean
namespace CCKP43

open scoped Classical
open SimpleGraph

/-- **Corrected CCKP Lemma 4.3 (positive form, `StrongAdj`):**
    If `M` is a matching and strong clique of `G` with `M.card = 2 * k` and `3 ≤ k`,
    then `G` contains a simple cycle (`Walk.IsCycle`) of length `2 * k`. -/
theorem cckp_lemma43 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k)
    (hM : IsMatchingSet G M)
    (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k

/-- **Corrected CCKP Lemma 4.3 (contrapositive, `StrongAdj` form, `M ⊆ C`):**
    In any `C_{2k}`-free graph (`k ≥ 3`), every matching `M ⊆ C` inside a strong clique `C`
    has cardinality at most `2 * k - 1`. -/
theorem cckp_lemma43_card_le {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C M : Finset (Sym2 V))
    (hC : IsStrongCliqueSet G C)
    (hMC : M ⊆ C)
    (hM : IsMatchingSet G M) :
    M.card ≤ 2 * k - 1

/-- **Headline Pure-Mathlib Statement (general vertex type `V`, `lineGraph.edist ≤ 2`):**
    No custom definitions appear in the statement except `M` being pairwise vertex-disjoint
    edges inside `C` (written directly inline so zero definition-audit indirection exists!). -/
theorem cckp_lemma43_mathlib {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C M : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hMC : M ⊆ C)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) :
    M.card ≤ 2 * k - 1

/-- **Exact `SoundnessC6_D5`-Style `SimpleGraph (Fin N)` Specialization:**
    Directly matches the signature style of `d5_batch/SoundnessC6_D5.lean`. -/
theorem cckp_lemma43_fin {N k : ℕ} (G : SimpleGraph (Fin N)) (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C M : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hMC : M ⊆ C)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : Fin N, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) :
    M.card ≤ 2 * k - 1 :=
  cckp_lemma43_mathlib G hk hC2k C M hC_edges hC_strong hMC hM_disj

/-- **Mathlib `SimpleGraph.Subgraph.IsMatching` Form (ready for Direction D Step 2 Tutte–Berge):**
    Any matching subgraph `S` whose edge set is contained in a strong clique `C` of a `C_{2k}`-free
    graph (`k ≥ 3`) has at most `2 * k - 1` edges. -/
theorem cckp_lemma43_subgraph {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (S : G.Subgraph) (hS : S.IsMatching)
    (hSC : S.edgeSet ⊆ (C : Set (Sym2 V))) :
    (C.filter fun e => e ∈ S.edgeSet).card ≤ 2 * k - 1

end CCKP43
```

Notice the anti-vacuity / fidelity strength of `cckp_lemma43_mathlib` and `cckp_lemma43_fin`: **ZERO custom predicates appear in their types** — every single notion (`SimpleGraph`, `Walk.IsCycle`, `Walk.length`, `edgeSet`, `lineGraph.edist`, `Finset`, `Sym2`, membership `v ∈ e`) is pure Mathlib!

---

## 2. Complete, Corrected Proof Outline at Lean Granularity

### 2.1 Summary of All Preprint Defects Fixed (Cross-Referenced to Both Audits)

| Defect ID | Location in `Main_2020_3_22.tex` | What Was Broken in Preprint | Exact Repair in This Formalization |
|---|---|---|---|
| **L1** | `lines 641–643` | $W(x) \subseteq V(M) \cap N_G(x)$ failed to exclude $x'$, forcing $x' \in W(x)$ and $x \in W'(x)$, breaking vertex-distinctness across Claims 4.4–4.6 & line 800. | Define `IsTransversal G M x W` strictly inside `MVerts (M.erase s(x, mate M x))` (so `x, mate M x ∉ W` and `W, W', {x, x'}` are pairwise disjoint). |
| **L2** | `lines 642, 686, 706, 745` | Fixing one arbitrary maximum $W(v)$ per vertex fails when $v$ sees both ends of an edge in $M \setminus \{vv'\}$ (explicit 12-vertex counterexample to literal line 706 in [D2_AUDIT.md:170](file:///workspace/research/STRC6/D2_AUDIT.md#L170)). | Prove Claims 4.4, 4.5, 4.6 directly in **transversal-free** form on 3 or 4 distinct edges of $M$ (`claim44_P3`, `claim44_triangle`, `claim45_P3_primes`, `claim46_edge_primes`), and deduce the **universal-over-all-valid-transversals** corollaries (`claim44_transversal_indep`, `claim45_transversal_no_P3`, `claim46_transversal_indep`) in 3 lines each! This cleanly fixes lines 686, 706, and 745 simultaneously. |
| **L3** | `line 748` | Typo `$|M'| = 2m - 3 \ge 5$` while $m = 3$ is still active. | Use `|M'| = 2 * k - 3 ≥ 3` at the start of Claim 4.6; split `k = 3` (1 explicit $C_6$) vs. `k ≥ 4` (`|M'| ≥ 5`) only inside Subcase 1; keep Subcase 2 uniform for all `k ≥ 3` (`1 ≤ 2k - 5 ≤ |M'| - 2`), handling `k = 3` via Failure Corollary Case (i). |
| **L4a** | `lines 607, 665, 688, 723, 765, 780` | Six implicit lifts from a $(v', M^*)$-path of length $L - 1$ to a $(v, M^*)$-path of length $L$ when $N_G(v) \cap V(M^* \setminus \{vv'\}) = \emptyset$. | Prove explicit helper `xmPath_lift_from_mate` in `PathLemma.lean` and bundle all three failure outcomes into `xmPath_failure_cases`. |
| **L4b** | `line 686` | Compressed "by symmetry" swap of $(x, x') \leftrightarrow (y, y')$ in Claim 4.4 Part 2. | Factor symmetric helper `claim44_part2_forces_adj` (proving `G.Adj r a` from `C_{2k}`-freeness) and invoke it twice on `(x, y)` and `(y, x)`, feeding `(x, r, y, z)` directly into `claim44_P3`. |
| **L4c** | `lines 575–584, 692, 725, 767, 789` | Unproved `obs:special`; unproved special-size-4 $\implies C_6$ and special-size-5 $\implies K_4$ triangle. | Prove `obs41_a`, `obs41_b`, `special_card4_has_C6`, and `special_card5_has_triangle` explicitly in `Special.lean`. |
| **L4d** | `lines 732–733` | Unproved `$|W(x)| \ge m$` (global maximality of $|W(x)|$ is actually unnecessary!). | Prove `exists_large_transversal` directly: for any single edge $e_0 = x_0 x_0' \in M$, strong-cliquehood covers all $2k - 1$ remaining edges of $M \setminus \{e_0\}$ by $x_0$ or $x_0'$, so one of $\{x_0, x_0'\}$ hits $\ge k$ edges; pass to a subset of size exactly $k$. |

---

### 2.2 Module Dependency DAG & Size Budget

```
                       CCKP43/Defs.lean (~210 LOC)
                      /             |             \
                     ▼              |              ▼
       CCKP43/Special.lean (~260)   |     CCKP43/BipartitePath.lean (~170)
                     |              |                       |
                     ▼              |                       |
      CCKP43/PathLemma.lean (~300)  |                       |
                     |              |                       |
                     ▼              |                       |
     CCKP43/Claims44_45.lean (~360) |                       |
                     \              |                      /
                      ▼             ▼                     ▼
                    CCKP43/Claim46_Main.lean (~380 LOC)
                                    |
                                    ▼
                       CCKP43/Sanity.lean (~210 LOC)
```

- **Total estimated size:** **~1,890 LOC** across 7 files (max single file `~380` LOC, keeping elaboration time and heap well within `-M 3000` and `< 2.3 GB` RSS).

---

### 2.3 Detailed Module-by-Module & Lemma-by-Lemma Decomposition

#### Module 1: `STRC6/cckp43/src/CCKP43/Defs.lean` (~210 LOC)
- **Targeted Mathlib imports:** `SimpleGraph.Basic`, `SimpleGraph.LineGraph`, `SimpleGraph.Metric`, `SimpleGraph.Paths`, `SimpleGraph.Matching`, `Data.Sym.Sym2`, `Data.Finset.Card`.
- **Contents & Named Lemmas:**
  1. `StrongAdj`, `IsStrongCliqueSet`, `IsMatchingSet` (~20 LOC).
  2. `strongAdj_iff_lineGraph_edist_le_two` (~55 LOC): exact two-way proof matching [HkBridge.lean:73-141](file:///workspace/research/STRC6/HkBridge.lean#L73-L141), using `SimpleGraph.lineGraph_adj_iff_exists`, `Walk.edist_le`, and `SimpleGraph.exists_walk_of_edist_ne_top`.
  3. `isMatchingSet_of_subgraph_isMatching` & `exists_subgraph_isMatching_of_isMatchingSet` (~30 LOC): forward direction uses `Subgraph.IsMatching.eq_of_adj_left` (`Matching.lean:108`); reverse builds `{ verts := MVerts M, Adj u v := s(u, v) ∈ M, ... }`.
  4. **Matching vertex set & total mate involution (~55 LOC):**
     - `def MVerts {V : Type*} (M : Finset (Sym2 V)) : Finset V := M.biUnion Sym2.toFinset`
     - `lemma mem_MVerts_iff : v ∈ MVerts M ↔ ∃ e ∈ M, v ∈ e` (via `Finset.mem_biUnion` + `Sym2.mem_toFinset`).
     - `noncomputable def mate {V : Type*} (M : Finset (Sym2 V)) (v : V) : V := if h : ∃ w, s(v, w) ∈ M then Classical.choose h else v`
       *(Crucial design win: `mate` takes only `M` and `v`, NOT a proof `hM : IsMatchingSet G M`, so `mate_of_subset` gives `M' ⊆ M → v ∈ MVerts M' → mate M' v = mate M v` with zero dependent-proof casts!)*
     - Basic lemmas (3–8 lines each):
       - `mate_spec (hM : IsMatchingSet G M) (hv : v ∈ MVerts M) : s(v, mate M v) ∈ M`
       - `mate_adj (hM) (hv) : G.Adj v (mate M v)`
       - `mate_ne (hM) (hv) : mate M v ≠ v` (from `G.loopless`)
       - `mate_mem_MVerts (hM) (hv) : mate M v ∈ MVerts M`
       - `mate_eq_iff (hM) : s(u, v) ∈ M ↔ u ∈ MVerts M ∧ mate M u = v`
       - `mate_mate (hM) (hv) : mate M (mate M v) = v`
       - `mate_injOn (hM) : Set.InjOn (mate M) (MVerts M : Set V)`
       - `same_edge_iff (hM) (hu) (hv) : s(u, mate M u) = s(v, mate M v) ↔ u = v ∨ u = mate M v`
       - `mate_of_subset (hM) (hsub : M' ⊆ M) (hv : v ∈ MVerts M') : mate M' v = mate M v`
       - `IsMatchingSet.subset (hM) (hsub : M' ⊆ M) : IsMatchingSet G M'` and `IsStrongCliqueSet.subset`
       - `mem_MVerts_erase_iff (hM) (hx : x ∈ MVerts M) : v ∈ MVerts (M.erase s(x, mate M x)) ↔ v ∈ MVerts M ∧ v ≠ x ∧ v ≠ mate M x`
       - `strongAdj_matching_edges (hM) (hS) (hu) (hv) (hne : s(u, mate M u) ≠ s(v, mate M v)) : G.Adj u v ∨ G.Adj u (mate M v) ∨ G.Adj (mate M u) v ∨ G.Adj (mate M u) (mate M v)`
  5. **List-based simple paths & cycle-gluing bridge to `Walk.IsCycle` (~50 LOC):**
     - `def pathEdges {V : Type*} : List V → List (Sym2 V)` (`[] => []`, `[_] => []`, `u :: v :: t => s(u, v) :: pathEdges (v :: t)`).
     - `lemma pathEdges_append_cons` & `lemma mem_pathEdges_endpoints` (if `s(a, b) ∈ pathEdges P` with `P.Nodup` and `b` is the head/last of `P`, then `a` is the second/penultimate vertex of `P`).
     - `def listToWalk {G : SimpleGraph V} : ∀ (a : V) (t : List V), (a :: t).IsChain G.Adj → G.Walk a ((a :: t).getLast (List.cons_ne_nil a t))` + simp lemmas for `.support` (`= a :: t`), `.length` (`= t.length`), and `.IsPath` (`↔ (a :: t).Nodup`).
     - **`theorem list_to_isCycle`** (~30 LOC):
       ```lean
       theorem list_to_isCycle {V : Type*} {G : SimpleGraph V} (L : List V)
           (h3 : 3 ≤ L.length) (hnd : L.Nodup) (hchain : L.IsChain G.Adj)
           (hclose : G.Adj (L.getLast (by intro h; simp [h] at h3))
                           (L.head (by intro h; simp [h] at h3))) :
           ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = L.length
       ```
       *Proof:* Decompose `L = u :: v :: rest` (`1 ≤ rest.length`), build `q := listToWalk v rest htail`, form `q' := q.concat hclose` (path by `Walk.concat_isPath_iff`), and `p := Walk.cons huv q'` (cycle by `Walk.cons_isCycle_iff` since `s(u, v) ∉ q.edges` via `Walk.fst_mem_support_of_mem_edges` and `s(u, v) ≠ s(r, u)` by `hnd`).
     - **`theorem glue_path_cycle`** (~20 LOC): Given a simple path `P : List V` (`2 ≤ P.length`, head `x`, last `r`, `P.Nodup`, `P.IsChain G.Adj`) and a nonempty closing tail `Q : List V` (`Q.Nodup`, `Q.IsChain G.Adj`, `∀ q ∈ Q, q ∉ P`, `G.Adj r (Q.head _)`, `G.Adj (Q.getLast _) x`), apply `list_to_isCycle (P ++ Q)` to obtain `∃ u p, p.IsCycle ∧ p.length = P.length + Q.length`!
     - **`theorem isCycle_exists_two_adj`** (~20 LOC, used in `Sanity.lean` for general `hairyK_tight`): Every vertex `w ∈ p.support` of `hp : p.IsCycle` has two distinct neighbors in `G` (via `p.getVert`, `hp.getVert_injOn'`, `hp.three_le_length`, and `p.adj_getVert_succ`).

---

#### Module 2: `STRC6/cckp43/src/CCKP43/Special.lean` (~260 LOC)
- **Imports:** `CCKP43.Defs`.
- **Definitions:**
  1. **`IsXMPath G M x r ℓ P`** (~15 LOC):
     ```lean
     structure IsXMPath {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V))
         (x r : V) (ℓ : ℕ) (P : List V) : Prop where
       len_pos : 1 ≤ ℓ
       length_eq : P.length = ℓ + 1
       nodup : P.Nodup
       chain : P.IsChain G.Adj
       verts_sub : ∀ v ∈ P, v ∈ MVerts M
       head_eq : P.head? = some x
       last_eq : P.getLast? = some r
       last_edge_not_mem : ∀ h : pathEdges P ≠ [], (pathEdges P).getLast h ∉ M
       matching_edges_in : ∀ u ∈ P, ∀ v ∈ P, s(u, v) ∈ M → s(u, v) ∈ pathEdges P
     ```
     - `lemma IsXMPath.end_mate_not_mem` (~20 LOC): If `IsMatchingSet G M` and `IsXMPath G M x r ℓ P`, then **`mate M r ∉ P`** (otherwise `s(r, mate M r) ∈ pathEdges P`; since `P.Nodup` and `r` is the last vertex of `P`, the only edge of `pathEdges P` containing `r` is the last edge, contradicting `last_edge_not_mem`).
     - `lemma IsXMPath.end_ne_start_and_mate` (~10 LOC): `r ≠ x ∧ r ≠ mate M x` (from `P.Nodup` + `P.length ≥ 2`, and if `r = mate M x` then `mate M r = x ∈ P`, contradicting `end_mate_not_mem`).
     - `lemma IsXMPath.end_edge_ne_start_edge` (~5 LOC): `s(r, mate M r) ≠ s(x, mate M x)`.
  2. **Coordinate-free `IsXSpecial G M x`** (~20 LOC):
     Define `specialA G M x : Finset V := (MVerts (M.erase s(x, mate M x))).filter (G.Adj x)`.
     ```lean
     structure IsXSpecial {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) (x : V) : Prop where
       mem : x ∈ MVerts M
       mate_isolated : ∀ u ∈ MVerts M, G.Adj (mate M x) u → u = x
       unique_nbr_per_edge : ∀ e ∈ M.erase s(x, mate M x),
         ∃ u ∈ e, G.Adj x u ∧ ¬ G.Adj x (mate M u)
       a_deg_two : ∀ u ∈ specialA G M x, ∀ v ∈ MVerts M, G.Adj u v → v = x ∨ v = mate M u
       b_clique : ∀ u ∈ specialA G M x, ∀ v ∈ specialA G M x, u ≠ v → G.Adj (mate M u) (mate M v)
     ```
     - Helper `lemma specialA_card` (~20 LOC): `IsMatchingSet G M → IsXSpecial G M x → (specialA G M x).card = M.card - 1` (bijection `u ↦ s(u, mate M u)` from `specialA G M x` to `M.erase s(x, mate M x)` via `Finset.card_bij`).
     - Helper `lemma specialA_disjoint_mates` (~10 LOC): For `u, v ∈ specialA G M x`, `u ≠ mate M v` (since `G.Adj x u` while `¬ G.Adj x (mate M v)` by `unique_nbr_per_edge`), and `x ∉ specialA`, `x ∉ (specialA).image (mate M)`.
- **Main Lemmas in `Special.lean`:**
  1. **`theorem obs41_a` (Observation 4.1(a), ~80 LOC):**
     ```lean
     theorem obs41_a {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V}
         (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
         (hcard : 3 ≤ M.card) (hx : x ∈ MVerts M) :
         (¬ ∃ r P, IsXMPath G M x r 2 P) ↔ IsXSpecial G M x
     ```
     - `→`: Prove the 4 fields in order: (i) `mate_isolated` (else `[x, mate M x, u]` is a length-2 `(x, M)`-path); (ii) `a_deg_two` (for any `u ∈ MVerts (M.erase e_x)` with `x ~ u` and any `v ∈ MVerts M \ {x, x', u, u'}` with `u ~ v`, `[x, u, v]` is a length-2 `(x, M)`-path); (iii) `unique_nbr_per_edge` (strong-cliquehood + `mate_isolated` gives $\ge 1$ neighbor per edge; if `x` saw both `u` and `u'`, pick a second edge `f ∈ M.erase e_x` using `3 ≤ M.card`, strong-cliquehood between `s(u, u')` and `f` gives a length-2 path `[x, u_0, v_0]`); (iv) `b_clique` (for distinct `u, v ∈ specialA`, strong-cliquehood between `s(u, u')` and `s(v, v')` + `a_deg_two` forces `u' ~ v'`).
     - `←`: Any length-2 `(x, M)`-path `[x, a, b]` must have `a ≠ x'` (by `mate_isolated`), hence `a ∈ specialA`, hence `b = mate M a` (by `a_deg_two` + `b ≠ x`), contradicting `last_edge_not_mem`.
  2. **`theorem obs41_b` (Observation 4.1(b), ~60 LOC):**
     ```lean
     theorem obs41_b {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V} {ℓ : ℕ}
         (hM : IsMatchingSet G M) (hcard : 3 ≤ M.card) (hsp : IsXSpecial G M x)
         (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ M.card) (hℓ2 : ℓ ≠ 2) :
         ∃ r P, IsXMPath G M x r ℓ P
     ```
     - `ℓ = 1`: pick `a ∈ specialA` (`card = M.card - 1 ≥ 2`), return `[x, a]`.
     - `3 ≤ ℓ ≤ M.card`: take `L_A := (specialA G M x).toList.take (ℓ - 1)` (length `ℓ - 1 ≥ 2`, `Nodup`, elements in `specialA`), write `L_A = a₂ :: rest` (`1 ≤ rest.length`), return `P := x :: a₂ :: mate M a₂ :: rest.map (mate M)`. Verify `IsXMPath` directly via `b_clique`, `specialA_disjoint_mates`, and `mate_injOn`.
  3. **`theorem special_card4_has_C6` (L4c, ~30 LOC):**
     If `IsMatchingSet G M'`, `M'.card = 4`, `IsXSpecial G M' z`, then `∃ u p, p.IsCycle ∧ p.length = 6`.
     *Proof:* `(specialA G M' z).card = 3`, extract 3 distinct `a, b, c ∈ specialA` via `Finset.two_lt_card`, apply `list_to_isCycle [z, a, mate M' a, mate M' b, mate M' c, c]`.
  4. **`theorem special_card5_has_triangle` (L4c, ~20 LOC):**
     If `IsMatchingSet G M'`, `M'.card = 5`, `IsXSpecial G M' w`, then there exist `a, b, c ∈ MVerts M'` on 3 pairwise distinct edges of `M'` with `G.Adj a b ∧ G.Adj a c ∧ G.Adj b c`.
     *Proof:* `(specialA G M' w).card = 4 > 2`, extract 3 distinct `u, v, t ∈ specialA` via `Finset.two_lt_card`, return `mate M' u, mate M' v, mate M' t` (`b_clique` gives all 3 edges).

---

#### Module 3: `STRC6/cckp43/src/CCKP43/PathLemma.lean` (~300 LOC)
- **Imports:** `CCKP43.Special`.
- **Named Lemmas:**
  1. **`lemma xmPath_prepend_nonM`** (~30 LOC):
     If `IsMatchingSet G M`, `x ∈ MVerts M`, `M' := M.erase s(x, mate M x)`, `y ∈ MVerts M'`, `G.Adj x y`, and `IsXMPath G M' y r ℓ Q`, then `IsXMPath G M x r (ℓ + 1) (x :: Q)`.
  2. **`lemma xmPath_lift_from_mate` (Explicit L4a Path-Lifting Helper, ~55 LOC):**
     ```lean
     lemma xmPath_lift_from_mate {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
         {v r : V} {ℓ : ℕ} {Q : List V}
         (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
         (hv : v ∈ MVerts M)
         (hno : ∀ u ∈ MVerts (M.erase s(v, mate M v)), ¬ G.Adj v u)
         (hQ : IsXMPath G M (mate M v) r ℓ Q) :
         IsXMPath G M v r (ℓ + 1) (v :: Q)
     ```
     *Proof:* Show `v ∉ Q`: if `v ∈ Q`, since `s(mate M v, v) ∈ M` and `mate M v` is the head of `Q` (`Q.Nodup`), the first edge of `Q` must be `s(mate M v, v)`, forcing `Q = mate M v :: v :: rest`. If `rest = []` (`ℓ = 1`), the last edge of `Q` is `s(mate M v, v) ∈ M`, contradicting `hQ.last_edge_not_mem`; if `rest = w :: _` (`ℓ ≥ 2`), then `G.Adj v w` with `w ∈ MVerts M \ {v, mate M v}`, contradicting `hno`. Once `v ∉ Q`, `v :: Q` satisfies all 9 fields of `IsXMPath` (with `s(v, mate M v)` as its first edge).
  3. **`lemma mate_has_nbr_of_isolated`** (~15 LOC): If `2 ≤ M.card`, `v ∈ MVerts M`, and `∀ u ∈ MVerts (M.erase s(v, mate M v)), ¬ G.Adj v u`, then `∃ u ∈ MVerts (M.erase s(v, mate M v)), G.Adj (mate M v) u`.
  4. **`theorem lem_path1` (Lemma 4.2, ~160 LOC):**
     ```lean
     theorem lem_path1 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V} {ℓ : ℕ}
         (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
         (hcard : 2 ≤ M.card) (hx : x ∈ MVerts M)
         (hnsp : ¬ IsXSpecial G M x)
         (hnbr : ∃ y ∈ MVerts (M.erase s(x, mate M x)), G.Adj x y)
         (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ M.card - 1) :
         ∃ r P, IsXMPath G M x r ℓ P
     ```
     *Proof (strong induction on `ℓ` via `Nat.strong_induction_on` so IH applies at BOTH `ℓ - 1` and `ℓ - 2`!):*
     - `ℓ = 1`: `[x, y]`.
     - `ℓ = 2`: `3 ≤ M.card`, apply `(obs41_a hM hS _ hx).not.mpr hnsp` + `by_contra`.
     - `ℓ ≥ 3` (`4 ≤ M.card`): set `M' := M.erase s(x, mate M x)` (`|M'| = M.card - 1 ≥ 3`). If `∃ r Q, IsXMPath G M' y r (ℓ - 1) Q`, apply `xmPath_prepend_nonM`. Otherwise, apply IH at `ℓ - 1` to `(M', y)`:
       - **Case 1 (`IsXSpecial G M' y`):** `obs41_b` forces `ℓ - 1 = 2` (`ℓ = 3`). Since `(specialA G M' y).card = |M'| - 1 ≥ 2`, pick distinct `z, w ∈ specialA G M' y` (`Finset.one_lt_card`, so `y ~ z, y ~ w, z' ~ w'`). Strong-cliquehood between `s(x, x')` and `s(z, z')` yields the 4 explicit length-3 `(x, M)`-paths: `[x, z, z', w']`, `[x, z', z, y]`, `[x, x', z, y]`, `[x, x', z', w']`.
       - **Case 2 (`y` has no neighbor in `M' \ {yy'}`):** By `mate_has_nbr_of_isolated` + `xmPath_lift_from_mate` (**L4a**), no `(y', M')`-path of length `ℓ - 2` exists (`1 ≤ ℓ - 2 ≤ |M'| - 2`). IH at `ℓ - 2` on `(M', y')` forces `IsXSpecial G M' y'`, and `obs41_b` forces `ℓ - 2 = 2` (`ℓ = 4`, `|M'| ≥ 4`). Since `(specialA G M' y').card = |M'| - 1 ≥ 3`, pick 3 distinct `z', w', r' ∈ specialA G M' y'` (`Finset.two_lt_card`, mates `z, w, r` form a triangle). Strong-cliquehood between `s(x, x')` and `s(z, z')` yields the 4 explicit length-4 `(x, M)`-paths: `[x, z, w, w', y']`, `[x, z', z, w, r]`, `[x, x', z, w, r]`, `[x, x', z', z, w]`.
  5. **`theorem xmPath_failure_cases` (3-Case Failure Corollary, ~40 LOC):**
     ```lean
     theorem xmPath_failure_cases {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
         {v : V} {L : ℕ}
         (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
         (hcard : 3 ≤ M.card) (hv : v ∈ MVerts M)
         (hL1 : 1 ≤ L) (hLm : L ≤ M.card - 1)
         (hno : ¬ ∃ r P, IsXMPath G M v r L P) :
         (L = 1 ∧ ∀ u ∈ MVerts (M.erase s(v, mate M v)), ¬ G.Adj v u) ∨
         (L = 2 ∧ IsXSpecial G M v) ∨
         (L = 3 ∧ IsXSpecial G M (mate M v))
     ```
     *Proof:* Split on whether `v` has a neighbor in `MVerts (M.erase s(v, mate M v))`. If yes, `lem_path1` + `obs41_b` force `L = 2 ∧ IsXSpecial G M v`. If no and `L = 1`, Case 1. If no and `L ≥ 2`, `mate_has_nbr_of_isolated` + `xmPath_lift_from_mate` (**L4a**) + `lem_path1` + `obs41_b` on `mate M v` at length `L - 1` force `L - 1 = 2 ∧ IsXSpecial G M (mate M v)`, i.e., Case 3!

---

#### Module 4: `STRC6/cckp43/src/CCKP43/BipartitePath.lean` (~170 LOC)
- **Imports:** `CCKP43.Defs`.
- **Named Lemmas:**
  1. **`lemma insertChain_spec`** & **`theorem redei_hamiltonian_path`** (~60 LOC):
     ```lean
     theorem redei_hamiltonian_path {α : Type*} (R : α → α → Prop) (S : Finset α)
         (hsemi : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R a b ∨ R b a) :
         ∃ L : List α, L.Nodup ∧ L.length = S.card ∧ (∀ a, a ∈ L ↔ a ∈ S) ∧ L.IsChain R
     ```
     *Proof:* `Finset.induction_on S`, inserting `a` into an `R`-chain `L` via `insertChain`: prepend if `R a b`, else recurse on `rest` (preserving `head? = some a ∨ head? = L.head?`, so `R b (head of recursive result)` always holds!). Zero index arithmetic.
  2. **`def altList`** (~50 LOC):
     `altList f [] = []`, `altList f [u] = [u]`, `altList f (u :: v :: rest) = u :: f u :: altList f (v :: rest)`.
     Lemmas: `altList_length` (`L ≠ [] → (altList f L).length = 2 * L.length - 1`), `altList_head`, `altList_getLast`, `altList_isChain` (from `L.IsChain (fun u v => G.Adj (f u) v)` + `∀ u ∈ L, G.Adj u (f u)`), and `altList_nodup` (from `L.Nodup`, `InjOn f`, and disjointness of `L` and `f '' L`).
  3. **`theorem bipartite_matching_cycle` (Lemma 2.1 Part 1 + Closing with `x`, ~60 LOC):**
     ```lean
     theorem bipartite_matching_cycle {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
         {x : V} {W : Finset V} {k : ℕ}
         (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
         (hx : x ∈ MVerts M)
         (hW_sub : ∀ u ∈ W, u ∈ MVerts (M.erase s(x, mate M x)) ∧ G.Adj x u)
         (hW_one : ∀ u ∈ W, ∀ v ∈ W, s(u, mate M u) = s(v, mate M v) → u = v)
         (hW_card : W.card = k)
         (hW_indep : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v)
         (hW'_indep : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj (mate M u) (mate M v)) :
         ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k
     ```
     *Proof:* Check semicompleteness of `R u v := G.Adj (mate M u) v` on `W` (by `strongAdj_matching_edges` + `hW_indep` + `hW'_indep`), get `L` via `redei_hamiltonian_path`, form `C := x :: altList (mate M) L` (length `1 + (2k - 1) = 2k`, `Nodup` since `{x}`, `W`, `W.image (mate M)` are pairwise disjoint), and apply `list_to_isCycle C`!

---

#### Module 5: `STRC6/cckp43/src/CCKP43/Claims44_45.lean` (~360 LOC)
- **Imports:** `CCKP43.PathLemma`.
- **Definitions & Named Lemmas:**
  1. **L1-Corrected Transversal Predicate (`IsTransversal`, ~20 LOC):**
     ```lean
     def IsTransversal {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V))
         (x : V) (W : Finset V) : Prop :=
       (∀ u ∈ W, u ∈ MVerts (M.erase s(x, mate M x)) ∧ G.Adj x u) ∧
       (∀ u ∈ W, ∀ v ∈ W, s(u, mate M u) = s(v, mate M v) → u = v)
     ```
     (Explicitly excludes `x` and `mate M x`, fixing Defect **L1**.)
  2. **`theorem claim44_P3` (Claim 4.4 Part 1, transversal-free 4-edge fan, ~120 LOC):**
     If `3 ≤ k`, `M.card = 2 * k`, `x, y, z, w ∈ MVerts M` lie on 4 pairwise distinct edges of `M`, and `G.Adj x y ∧ G.Adj x z ∧ G.Adj x w ∧ G.Adj y z ∧ G.Adj z w`, then `∃ u p, p.IsCycle ∧ p.length = 2 * k`.
     *Proof:* Set `M' := ((M.erase e_x).erase e_y).erase e_z` (`|M'| = 2k - 3 ≥ 3`, `w ∈ MVerts M'`).
     - If `∃ r P, IsXMPath G M' w r (2 * k - 4) P`: strong-cliquehood between `e_x` and `e_r` + `glue_path_cycle` on the 4 closing tails `[x, y, z]`, `[x', x, z]`, `[r', x, z]`, `[r', x', x]` (`length = (2k - 3) + 3 = 2k`).
     - Else `xmPath_failure_cases` on `(M', w, L = 2k - 4)` (note `2 ≤ 2k - 4 = |M'| - 1`, parity rules out `2k - 4 = 3`) forces `k = 3` and `IsXSpecial G M' w` (`|M'| = 3`, `(specialA G M' w).card = 2`). Pick distinct `s, r ∈ specialA G M' w`; strong-cliquehood between `e_x` and `e_r` gives the 4 explicit $C_6$'s `[x, r, r', s', s, w]`, `[x, r', s', s, w, z]`, `[x, x', r, w, z, y]`, `[x, x', r', s', s, w]` via `list_to_isCycle`.
  3. **`private lemma claim44_part2_forces_adj` (L4b symmetric helper, ~45 LOC)** & **`theorem claim44_triangle` (Claim 4.4 Part 2, ~70 LOC):**
     If `3 ≤ k`, `M.card = 2 * k`, `x, y, z ∈ MVerts M` lie on 3 pairwise distinct edges of `M`, and `G.Adj x y ∧ G.Adj x z ∧ G.Adj y z`, then `∃ u p, p.IsCycle ∧ p.length = 2 * k`.
     *Proof:* By contradiction (`hC2k`). Set `M' := (M.erase e_x).erase e_y` (`|M'| = 2k - 2 ≥ 4`, `z ∈ MVerts M'`).
     - If `∃ r P, IsXMPath G M' z r (2 * k - 4) P`: invoke `claim44_part2_forces_adj` (which rules out `r ~ a', r' ~ a, r' ~ a'` via `glue_path_cycle` with tails `[a', a, b]`, `[r', a, b]`, `[r', a', a]`) twice — on `(x, y)` to get `G.Adj r x` and on `(y, x)` to get `G.Adj r y` — then apply `claim44_P3` to `(x, r, y, z)` (4 distinct edges)!
     - Else `xmPath_failure_cases` (parity rules out `2k - 4 = 3`) forces `k = 3` and `IsXSpecial G M' z` (`|M'| = 4`) $\implies$ `special_card4_has_C6`.
  4. **`theorem claim44_transversal_indep` (L2-fixed universal Claim 4.4, ~10 LOC):**
     For every `x ∈ MVerts M` and every `W` with `IsTransversal G M x W`, if `∃ y ∈ W, ∃ z ∈ W, G.Adj y z`, then `∃ u p, p.IsCycle ∧ p.length = 2 * k`. (Immediate 5-line wrapper around `claim44_triangle`!)
  5. **`private lemma claim45_aux` (~70 LOC)** & **`theorem claim45_P3_primes` (Claim 4.5, ~25 LOC)** & **`theorem claim45_transversal_no_P3` (~10 LOC):**
     If `3 ≤ k`, `M.card = 2 * k`, `x, y, z, w ∈ MVerts M` on 4 pairwise distinct edges of `M`, `x ~ y, x ~ z, x ~ w`, and `y' ~ z', z' ~ w'`, then `∃ u p, p.IsCycle ∧ p.length = 2 * k`.
     *Proof:*
     - `k = 3`: `list_to_isCycle [x, y, y', z', w', w]` (5 lines).
     - `k ≥ 4`: by contradiction (`hC2k`). `claim44_triangle` rules out `y ~ w` (triangle `x-y-w`) and `y' ~ w'` (triangle `y'-z'-w'`, cleanly fixing **Defect L2 at line 706**!). Strong-cliquehood between `e_y` and `e_w` gives `y ~ w' ∨ w ~ y'`; both cases dispatch to `claim45_aux` (swapping `y ↔ w` in the second). Inside `claim45_aux` (`G.Adj y w'`): set `M' := ((M.erase e_x).erase e_y).erase e_z` (`|M'| = 2k - 3 ≥ 5`, `w' ∈ MVerts M'`, `L = 2k - 5 ≥ 3`).
       - If `∃ r P, IsXMPath G M' w' r (2 * k - 5) P`: `glue_path_cycle` on `[x, y, y', z']`, `[x', x, z, z']`, `[r', x, z, z']`, `[r', x', x, y]` (`length = (2k - 4) + 4 = 2k`).
       - Else `xmPath_failure_cases` (since `L ≥ 3`) forces `k = 4` (`|M'| = 5`) and `IsXSpecial G M' w` $\implies$ `special_card5_has_triangle` $\implies$ `claim44_triangle`!

---

#### Module 6: `STRC6/cckp43/src/CCKP43/Claim46_Main.lean` (~380 LOC)
- **Imports:** `CCKP43.Claims44_45`, `CCKP43.BipartitePath`.
- **Named Lemmas:**
  1. **`private lemma claim46_subcase1` (`G.Adj w z'`, ~70 LOC):**
     - `k = 3`: `list_to_isCycle [x, y, w', w, z', z]`.
     - `k ≥ 4`: `M' := ((M.erase e_y).erase e_z).erase e_w` (`|M'| = 2k - 3 ≥ 5`, `L = 2k - 5 ≥ 3`).
       - If `∃ r P, IsXMPath G M' x r (2 * k - 5) P`: strong-cliquehood between `e_r` and `e_z` + `glue_path_cycle` on `[z, z', y', y]`, `[z', w, w', y]`, `[r', z, z', w]`, `[r', z', y', y]`.
       - Else `xmPath_failure_cases` forces `k = 4` (`|M'| = 5`) and `IsXSpecial G M' x'` $\implies$ `special_card5_has_triangle` $\implies$ `claim44_triangle`.
  2. **`private lemma claim46_subcase2` (`G.Adj w' z`, ALL `k ≥ 3` — L3 fixed, ~110 LOC):**
     - `M' := ((M.erase e_y).erase e_z).erase e_w` (`|M'| = 2k - 3 ≥ 3`, `1 ≤ L = 2k - 5 ≤ |M'| - 2`).
     - If `∃ r P, IsXMPath G M' x r (2 * k - 5) P`: strong-cliquehood between `e_r` and `e_z` + `glue_path_cycle` on `[z, z', y', y]`, `[z', z, w', w]`, `[r', z, w', w]`, `[r', z', y', y]` (valid for ALL `k ≥ 3`, including `k = 3` where `P = [x, r]`!).
     - Else `xmPath_failure_cases` gives 3 cases (Case (ii) `2k - 5 = 2` impossible by parity):
       - **Case (i):** `2k - 5 = 1` (`k = 3`, `|M'| = 3`) and `x` has no neighbor in `MVerts (M'.erase e_x)`. Since `(M'.erase e_x).card = 2`, extract its two distinct edges `e_a, e_b` (`Finset.one_lt_card`), and by strong-cliquehood with `e_x` pick endpoints `a' ∈ e_a`, `b' ∈ e_b` with `x' ~ a'` and `x' ~ b'` (mates `a := mate M a'`, `b := mate M b'`). If `y ~ a ∧ y ~ b`, `list_to_isCycle [y, a, a', x', b', b]`. Otherwise WLOG `¬ G.Adj y a` (factor symmetric 15-line helper): strong-cliquehood between `e_y` and `e_a` gives `a' ~ y`, `a' ~ y'`, or `a ~ y'`, yielding `list_to_isCycle` on `[x, x', a', y, w', w]`, `[x, x', a', y', z', z]`, or `[x, x', a', a, y', y]`.
       - **Case (iii):** `2k - 5 = 3` (`k = 4`, `|M'| = 5`) and `IsXSpecial G M' x'` $\implies$ `special_card5_has_triangle` $\implies$ `claim44_triangle`.
  3. **`theorem claim46_edge_primes` (~40 LOC)** & **`theorem claim46_transversal_indep` (~10 LOC):**
     Given `x, y, z, w ∈ MVerts M` on 4 distinct edges with `x ~ y, x ~ z, x ~ w` and `y' ~ z'`: by `claim44_triangle`, `{y, z, w}` is independent; by `claim45_P3_primes`, `¬ (w' ~ y')` and `¬ (w' ~ z')`; by `claim44_triangle` on `{z', y', w}`, not both `w ~ y'` and `w ~ z'` (cleanly fixing **Defect L2 at line 745**!). WLOG (swapping `y ↔ z` if needed) `¬ G.Adj w y'`, forcing `G.Adj y w'` by strong-cliquehood between `e_y` and `e_w`. Split on `G.Adj w z'` (`claim46_subcase1`) vs `¬ G.Adj w z'` (forcing `G.Adj w' z`, `claim46_subcase2`).
  4. **`lemma exists_large_transversal` (L4d, ~45 LOC):**
     If `3 ≤ k`, `M.card = 2 * k`, then `∃ x ∈ MVerts M, ∃ W : Finset V, IsTransversal G M x W ∧ W.card = k`.
     *Proof:* Pick any `e₀ ∈ M`, write `e₀ = s(x₀, x₀')`, `M_rest := M.erase e₀` (`card = 2k - 1`). Every `e ∈ M_rest` lies in `S₀ ∪ S₁` where `Sᵢ = M_rest.filter (fun e => ∃ u ∈ e, G.Adj xᵢ u)`. By `Finset.card_union_le`, `S₀.card + S₁.card ≥ 2k - 1`, so some `x ∈ {x₀, x₀'}` has `S_x.card ≥ k`. Pass to `T ⊆ S_x` with `T.card = k` (`Finset.exists_subset_card_eq`), choose one `x`-neighbor `f e ∈ e` for each `e ∈ T`, and set `W := T.image f`.
  5. **Main Theorems (`~105 LOC`):**
     - `cckp_lemma43`: Obtain `x, W` with `IsTransversal G M x W` and `W.card = k ≥ 3` (`exists_large_transversal`). Assume `¬ ∃ u p, p.IsCycle ∧ p.length = 2 * k`; then `W` is independent (`claim44_transversal_indep`) and `W'` is independent (`claim46_transversal_indep`, picking a third `w ∈ W \ {y, z}` via `W.card = k ≥ 3`), so `bipartite_matching_cycle` yields a `C_{2k}`, contradiction!
     - `cckp_lemma43_card_le`: By contradiction, if `2 * k ≤ M.card`, extract `M₀ ⊆ M` of card `2 * k` (`Finset.exists_subset_card_eq`), note `IsMatchingSet G M₀` and `IsStrongCliqueSet G M₀` (via `M₀ ⊆ M ⊆ C`), apply `cckp_lemma43`.
     - `cckp_lemma43_mathlib`, `cckp_lemma43_fin`, `cckp_lemma43_subgraph`: Thin wrappers converting `lineGraph.edist ≤ 2` via `strongAdj_iff_lineGraph_edist_le_two` and `Subgraph.IsMatching` via `isMatchingSet_of_subgraph_isMatching`.

---

#### Module 7: `STRC6/cckp43/src/CCKP43/Sanity.lean` (~210 LOC)
- **Imports:** `CCKP43.Claim46_Main`.
- **Anti-Vacuity, Tightness, and Hypothesis-Sharpness Theorems:**
  1. **`theorem hairyK_tight` (General `k ≥ 3` tightness on `Fin (4 * k - 2)`, ~80 LOC):**
     Construct `hairyK k : SimpleGraph (Fin (4 * k - 2))` where `[0, 2k - 1)` is `K_{2k-1}` and each pendant leaf `2k - 1 + i` (`i < 2k - 1`) is adjacent only to `i`. Take `M := (Finset.univ : Finset (Fin (2 * k - 1))).image (fun i => s(core i, leaf i))` (`M.card = 2 * k - 1`). Prove:
     - `IsMatchingSet (hairyK k) M` and `M.card = 2 * k - 1`,
     - `∀ e₁ ∈ M, ∀ e₂ ∈ M, (hairyK k).lineGraph.edist e₁ e₂ ≤ 2` (every pair of pendant edges is bridged by the core edge `s(core i, core j)`),
     - `¬ ∃ (u : Fin (4 * k - 2)) (p : (hairyK k).Walk u u), p.IsCycle ∧ p.length = 2 * k` (using `isCycle_exists_two_adj`: every leaf has degree 1, so `p.support.tail.toFinset ⊆ core`, contradicting `2 * k ≤ 2 * k - 1`!).
     This proves for **every `k ≥ 3`** that the hypotheses of `cckp_lemma43_mathlib` are satisfiable and the upper bound `2 * k - 1` is **exact**.
  2. **`theorem hairyK5_matching_decide` (Concrete `k = 3`, `Fin 10` kernel-`decide` check, ~50 LOC):**
     Explicit decidable adjacency on `Fin 10` (`hairyK5` core `{0..4}` + leaves `{5..9}`) and explicit 5-edge list `M5 := [(0,5),(1,6),(2,7),(3,8),(4,9)]`, verifying `M5.card = 5`, matching disjointness, `StrongAdj` pairwise, and `hairyK5` leaf degree 1 via kernel `decide` (and `lineGraph.edist ≤ 2` + `C_6`-free via `strongAdj_iff_lineGraph_edist_le_two` + `isCycle_exists_two_adj`), PLUS instantiating `cckp_lemma43_fin` to confirm `M5.card ≤ 5` elaborates with zero friction.
  3. **`theorem k2_counterexample` (`k = 2` sharpness witness on `Fin 8`, ~60 LOC):**
     Explicit `x₁`-special matching of size `4` on `Fin 8` (matching `{0-1, 2-3, 4-5, 6-7}`, star `0 ~ 2, 4, 6`, triangle `3 ~ 5 ~ 7 ~ 3`). Prove:
     - `M4.card = 4 = 2 * 2 > 2 * 2 - 1`,
     - `IsMatchingSet` and `lineGraph.edist ≤ 2` pairwise (via `decide` + `strongAdj_iff_lineGraph_edist_le_two`),
     - `¬ ∃ (u : Fin 8) (p : G.Walk u u), p.IsCycle ∧ p.length = 4` (by `p.getVert 0..3` + `hp.getVert_injOn'` + `decide` on the $8^4$ 4-tuples, or 15-line degree proof: `1` has deg 1, `2, 4, 6` have deg 2 with non-adjacent second neighbors to `0` except via `3, 5, 7`, and `{3, 5, 7}` has only 3 vertices).
  4. **`theorem positive_nonvacuity_k3` (~20 LOC):**
     Concrete 12-vertex graph (`hairyK` core `K_6` + 6 leaves on `Fin 12`) instantiating `cckp_lemma43` at `k = 3` (`M.card = 6`) to obtain `∃ u p, p.IsCycle ∧ p.length = 6`, proving the positive theorem's hypotheses are inhabited.

---

### 2.4 Mathlib API Summary (Verified Against Pinned `v4.33.1` Checkout)

| Concept | Exact Mathlib Module & Declarations Used |
|---|---|
| Graphs & edges | `Mathlib.Combinatorics.SimpleGraph.Basic`: `SimpleGraph`, `SimpleGraph.Adj`, `SimpleGraph.edgeSet`, `SimpleGraph.mem_edgeSet`, `SimpleGraph.loopless`, `SimpleGraph.symm` |
| Line graph & distance | `Mathlib.Combinatorics.SimpleGraph.LineGraph` + `Metric`: `SimpleGraph.lineGraph`, `SimpleGraph.lineGraph_adj_iff_exists`, `SimpleGraph.edist`, `SimpleGraph.exists_walk_of_edist_ne_top`, `Walk.edist_le` |
| Walks, paths, cycles | `Mathlib.Combinatorics.SimpleGraph.Paths` (+ `Walk.Basic`, `Walk.Operations`, `Walk.Traversal`): `SimpleGraph.Walk`, `Walk.IsPath`, `Walk.IsCycle`, `Walk.cons_isCycle_iff`, `Walk.concat_isPath_iff`, `Walk.edges_concat`, `Walk.fst_mem_support_of_mem_edges`, `Walk.isPath_def`, `Walk.IsCycle.three_le_length`, `Walk.IsCycle.getVert_injOn'`, `Walk.adj_getVert_succ`, `Walk.getVert_zero`, `Walk.getVert_length` |
| Matchings | `Mathlib.Combinatorics.SimpleGraph.Matching`: `SimpleGraph.Subgraph`, `SimpleGraph.Subgraph.IsMatching`, `SimpleGraph.Subgraph.IsMatching.eq_of_adj_left`, `SimpleGraph.Subgraph.edgeSet_subset` |
| Unordered pairs | `Mathlib.Data.Sym.Sym2`: `Sym2`, `s(a, b)`, `Sym2.ind`, `Sym2.eq_iff`, `Sym2.mem_iff`, `Sym2.toFinset`, `Sym2.mem_toFinset` |
| Finite sets & cardinality | `Mathlib.Data.Finset.Card` (+ `Finset.Powerset` / `Fintype.Card`): `Finset.card`, `Finset.biUnion`, `Finset.erase`, `Finset.filter`, `Finset.image`, `Finset.card_bij`, `Finset.one_lt_card`, `Finset.two_lt_card`, `Finset.exists_subset_card_eq`, `Finset.toList`, `Finset.card_union_le` |
| Chains & lists | `Batteries.Data.List.Basic` (transitively imported by `SimpleGraph.Walk.Basic`): `List.IsChain`, `List.isChain_cons_cons`, `List.Nodup`, `List.nodup_cons`, `List.nodup_append`, `List.head?`, `List.getLast?` |

---

## 3. Anti-Vacuity, Statement-Fidelity & Adversarial Tamper Checks

The fresh verifier (and Hydrogen pre-flight) must run all of the following checks to rule out vacuous hypotheses, subtle misformalizations, or axiom leaks:

### 3.1 Anti-Vacuity & Sharpness Matrix (Compiled in `Sanity.lean` + Checked in `AuditTypes.lean`)

| ID | Check | What It Proves |
|---|---|---|
| **S1** | `hairyK5_matching_decide` (`k = 3`, `Fin 10`) | Hypotheses of `cckp_lemma43_fin` are satisfiable at `k = 3` (verified by kernel `decide`) and the bound `|M| ≤ 5` is **tight** (`|M| = 5` attained). |
| **S2** | `hairyK_tight` (all `k ≥ 3`, `Fin (4 * k - 2)`) | Hypotheses of `cckp_lemma43_mathlib` are satisfiable and the bound `|M| ≤ 2 * k - 1` is **tight for EVERY `k ≥ 3`**. |
| **S3** | `positive_nonvacuity_k3` (`k = 3`, `Fin 12`) | Hypotheses of the positive theorem `cckp_lemma43` (`|M| = 2k`) are non-vacuous and yield a concrete `Walk.IsCycle` of length `6`. |
| **S4** | `k2_counterexample` (`k = 2`, `Fin 8`) | An `x₁`-special matching of size `4` is `C_4`-free and a strong clique (`lineGraph.edist ≤ 2`), proving `3 ≤ k` is **necessary** (`k = 2` is false). |
| **S5** | `subgraph_nonvacuity_k3` (`k = 3`, `Fin 10`) | A concrete `S : hairyK5.Subgraph` satisfies `S.IsMatching` with 5 edges inside `hairyK5`, confirming `cckp_lemma43_subgraph` is non-vacuous. |

### 3.2 Adversarial Tamper Suite (`T1–T6`, Run Strictly Inside `/tmp/verify_cckp43/`)

Each mutation is applied to an isolated copy in `/tmp/verify_cckp43/` and compiled via `run_low_d5.sh 3000`:

| ID | Mutation in `/tmp/verify_cckp43/` | Expected Outcome |
|---|---|---|
| **T1** | Tighten `M.card ≤ 2 * k - 1` to `M.card ≤ 2 * k - 2` in `cckp_lemma43_mathlib`. | **MUST FAIL** to compile (`hairyK_tight` refutes it). |
| **T2** | Relax `hk : 3 ≤ k` to `hk : 2 ≤ k` in `cckp_lemma43_mathlib`. | **MUST FAIL** to compile (`k2_counterexample` refutes it). |
| **T3** | Drop `hC_strong` (strong-clique hypothesis) from `cckp_lemma43_mathlib`. | **MUST FAIL** to compile (induced matching `6 K_2` is `C_6`-free with `|M| = 6`). |
| **T4** | Drop `hM_disj` (matching vertex-disjointness) from `cckp_lemma43_mathlib`. | **MUST FAIL** to compile (star `K_{1,6}` is `C_6`-free with 6 strongly adjacent edges). |
| **T5** | Replace `p.length = 2 * k` by `p.length = 2 * k + 1` in `cckp_lemma43_mathlib`. | **MUST FAIL** to compile (`K_{6,6}` is `C_7`-free with a size-6 strong-clique matching). |
| **T6** | Replace one sub-proof body in `Claims44_45.lean` with `sorry`. | Compilation emits `declaration uses 'sorry'` AND `#print axioms CCKP43.cckp_lemma43_mathlib` **MUST expose `sorryAx`**. |

---

## 4. Build Procedure (Hydrogen) & Reporting Format

### 4.1 Directory & Storage Rules

1. **Workspace writes (STRICT):** Hydrogen writes **ONLY** inside `/workspace/research/STRC6/cckp43/`:
   - `/workspace/research/STRC6/cckp43/src/CCKP43/{Defs,Special,PathLemma,BipartitePath,Claims44_45,Claim46_Main,Sanity}.lean`
   - `/workspace/research/STRC6/cckp43/BUILD_REPORT.md`
   - `/workspace/research/STRC6/cckp43/HASHES.sha256`
   **NEVER** write `.olean` files into `/workspace/research/STRC6/cckp43/` (protects `/workspace` disk floor). **NEVER** modify `PLAN.md`, `PLAN.md.sha256`, or any other directory in `/workspace/research/STRC6/`.
2. **`.olean` and scratch location:** Strictly under `/tmp/cckp43/` (`mkdir -p /tmp/cckp43/CCKP43`).
3. **Zero Mathlib/Lake rebuilds, zero installs, zero SAT runs.**

### 4.2 Exact Sequential Build Commands

Every `lean` process MUST run sequentially (one module at a time) through `/workspace/research/STRC6/run_low_d5.sh 3000` with `-j1 -M 3000 -s 65536` (it will wait automatically on the memory gate if `W=29` or `memacct` is busy — do **not** bypass `run_low_d5.sh`):

```bash
mkdir -p /tmp/cckp43/CCKP43
FC_LP="$(cd /workspace/conjectures/formal-conjectures && lake env printenv LEAN_PATH)"
LP="${FC_LP}:/tmp/cckp43"
LEAN="/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
SRC="/workspace/research/STRC6/cckp43/src"
OUT="/tmp/cckp43"

for mod in Defs Special PathLemma BipartitePath Claims44_45 Claim46_Main Sanity; do
  /workspace/research/STRC6/run_low_d5.sh 3000 env LEAN_PATH="$LP" \
    "$LEAN" -j1 -M 3000 -s 65536 -R "$SRC" \
    -o "$OUT/CCKP43/${mod}.olean" "$SRC/CCKP43/${mod}.lean"
done
```

**Expected resource envelope:**
- Per module: `2 – 12 s` active CPU, `1.5 – 2.25 GB` peak RSS (hard-capped by `-M 3000`, targeting `< 2.5 GB` `nextwatch` warn threshold).
- **RSS mitigation rule:** Never `import Mathlib` or `import Mathlib.Tactic`; keep every proof block `< 55` lines; avoid `simp [*]` over large contexts; if any file approaches `2,350 MB` RSS, split `Claim46_Main.lean` into `Claim46.lean` + `Main.lean`.

### 4.3 Mandatory Axiom & Static Hygiene Gate

1. End `Defs.lean`, `Special.lean`, `PathLemma.lean`, `BipartitePath.lean`, `Claims44_45.lean`, `Claim46_Main.lean`, and `Sanity.lean` with `#print axioms` on every exported theorem. Every single theorem MUST satisfy:
   $$\mathrm{axioms} \subseteq \{\texttt{propext},\; \texttt{Classical.choice},\; \texttt{Quot.sound}\}.$$
2. Static regex scan across `/workspace/research/STRC6/cckp43/src/CCKP43/*.lean` MUST return **0 matches**:
   ```bash
   grep -rnE '\b(sorry|admit|native_decide|unsafe|partial|implemented_by|extern|csimp|opaque|debug)\b|axiom |import Mathlib\.Tactic|import Mathlib$|#eval' \
     /workspace/research/STRC6/cckp43/src/CCKP43/*.lean
   ```

### 4.4 Required Reporting Format (`STRC6/cckp43/BUILD_REPORT.md` + `HASHES.sha256`)

Match the established convention in [d5_lemmas/BUILD_REPORT.md](file:///workspace/research/STRC6/d5_lemmas/BUILD_REPORT.md):
1. **Header & Epistemic Status:** `Status: READY FOR VERIFY` (explicitly stating `Candidate` — independent verification pending, scope strictly corrected CCKP Lemma 4.3, no Direction D claim yet).
2. **Sequential Build Table:** All 7 modules with exact LOC, `rc` (`0`), errors/warnings (`0 / 0`), wall time (s), peak RSS (KB & MB via `resource.getrusage(RUSAGE_CHILDREN)`), and `.olean` byte size in `/tmp/cckp43/CCKP43/`.
3. **Filesystem & Immutability Check:** Verify `sha256sum -c PLAN.md.sha256` passes `OK`, zero `.olean` files exist under `/workspace/research/STRC6/cckp43/`, and zero files outside `STRC6/cckp43/` (besides `run_low_d5.log`) were touched.
4. **Static Hygiene & Verbatim `#print axioms` Output:** Paste the exact hygiene grep result (`0 matches`) and verbatim `#print axioms` lines for all exported theorems across all 7 modules.
5. **Anti-Vacuity & Fidelity Check Log:** Confirm `Sanity.lean` (`S1–S5`) compiled cleanly (`rc = 0`, 0 warnings) and every exported signature matches `PLAN.md §1.3` verbatim.
6. **Frozen Checksums:** Record `sha256sum` of all 7 `.lean` files + `BUILD_REPORT.md` in `STRC6/cckp43/HASHES.sha256` (relative paths so `sha256sum -c HASHES.sha256` passes in `STRC6/cckp43/`).

---

## 5. Independent Verifier Checklist (Fresh Neon)

A fresh, independent Neon session (which did not write the proofs) MUST execute every item below before upgrading status from `Candidate` to `VERIFIED` and recording its verdict in `STRC6/cckp43/VERIFY.md` (+ `.sha256`):

1. **Checksum & Workspace Cleanliness Audit:**
   - Run `(cd /workspace/research/STRC6/cckp43 && sha256sum -c PLAN.md.sha256 && sha256sum -c HASHES.sha256)` — all `OK`.
   - Confirm zero `.olean` files exist anywhere inside `/workspace/research/STRC6/cckp43/`.
   - Confirm zero modifications outside `STRC6/cckp43/` (except `run_low_d5.log`).
2. **Zero-Reuse From-Scratch Rebuild in `/tmp/verify_cckp43/`:**
   - Copy **ONLY** `.lean` files from `/workspace/research/STRC6/cckp43/src/CCKP43/` into `/tmp/verify_cckp43/src/CCKP43/` (0 `.olean` files; assert `'/tmp/cckp43' not in LEAN_PATH` and `'STRC6' not in LEAN_PATH`).
   - Compile all 7 modules sequentially via `run_low_d5.sh 3000` with `lean -j1 -M 3000 -s 65536 -R /tmp/verify_cckp43/src -o /tmp/verify_cckp43/out/CCKP43/${mod}.olean ...`.
   - Require `rc = 0`, `0` errors, `0` warnings, peak RSS `< 2,500 MB` on every module.
3. **Statement Fidelity & Anti-Shadowing Audit (`AuditTypes.lean` in `/tmp/verify_cckp43/`):**
   - Write an independent Lean file `/tmp/verify_cckp43/AuditTypes.lean` importing `CCKP43.Claim46_Main` and `CCKP43.Sanity`, containing explicit `@`-annotated `example` declarations asserting the exact types in **§1.3** for:
     - `strongAdj_iff_lineGraph_edist_le_two`, `isMatchingSet_of_subgraph_isMatching`, `exists_subgraph_isMatching_of_isMatchingSet`,
     - `obs41_a`, `obs41_b`, `lem_path1`, `xmPath_failure_cases`, `redei_hamiltonian_path`,
     - `claim44_transversal_indep`, `claim45_transversal_no_P3`, `claim46_transversal_indep`,
     - `cckp_lemma43`, `cckp_lemma43_card_le`, `cckp_lemma43_mathlib`, `cckp_lemma43_fin`, `cckp_lemma43_subgraph`,
     - `hairyK_tight`, `hairyK5_matching_decide`, `k2_counterexample`, `positive_nonvacuity_k3`.
   - Verify no shadowed `SimpleGraph`, `Walk`, `IsCycle`, `lineGraph`, `edist`, or `Finset` names exist anywhere in `CCKP43`.
   - Run `#print axioms` in `AuditTypes.lean` on every single audited theorem and confirm `⊆ {propext, Classical.choice, Quot.sound}`.
4. **Mathematical Fidelity Review vs. Paper (`Main_2020_3_22.tex`) & Audits (`D2_AUDIT.md`, `D2B_AUDIT.md`):**
   - Inspect `cckp_lemma43_mathlib` and `cckp_lemma43_fin`: confirm they use pure Mathlib `SimpleGraph`, `Walk.IsCycle`, `Walk.length = 2 * k`, `G.lineGraph.edist ≤ 2`, `M ⊆ C`, pairwise vertex-disjointness of `M`, `3 ≤ k`, and conclusion `M.card ≤ 2 * k - 1`.
   - Inspect `Defs.lean`, `Special.lean`, `PathLemma.lean`, `Claims44_45.lean`, `Claim46_Main.lean` to confirm:
     - **L1:** `IsTransversal` excludes `x` and `mate M x`.
     - **L2:** Claims 4.4–4.6 hold universally over all valid transversals (no fixed `W(v)` assumption).
     - **L3:** Claim 4.6 handles `|M'| = 2k - 3 ≥ 3` (specifically `k = 3` cleanly in both subcases).
     - **L4:** `obs41_a`, `obs41_b`, `xmPath_lift_from_mate`, and `exists_large_transversal` are fully proved.
5. **Independent Static Hygiene Scan:** Run the §4.3 regex scan (+ check `set_option` and `local instance`) across all `.lean` files in `STRC6/cckp43/src/` — require **0 banned matches**.
6. **Anti-Vacuity (`S1–S5`) & Full Adversarial Tamper Suite (`T1–T6`):**
   - Confirm `S1–S5` compile and pass in `AuditTypes.lean`.
   - Execute all 6 mutations **T1–T6** (§3.2) strictly inside `/tmp/verify_cckp43/` and record observed failure / `sorryAx` detection for each.
7. **Cleanup & Honest Verdict:** Remove `/tmp/verify_cckp43/`, write `STRC6/cckp43/VERIFY.md` (+ `VERIFY.md.sha256`) with per-theorem verification table, tamper table, and explicit `PASS` / `FAIL` verdict (scoped strictly to CCKP Lemma 4.3).
