/-
  `SoundnessC6.lean`: End-to-end soundness of the `C6`-augmented SAT encoding and
  conditional `ω_S ≤ 11` bound for `C6Free` graphs of max degree `Δ ≤ 4`.
-/

import ReductionC6
import CasesC6
import CNFC6
import CutsD4
import Soundness

namespace Erdos149

open scoped Classical
open SimpleGraph

/-! ### 1. `C6`-Cut Soundness under `baseAssign` -/

def c6TupleAt (t : C6Tuple) : Fin 6 → ℕ
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2.1
  | ⟨3, _⟩ => t.2.2.2.1
  | ⟨4, _⟩ => t.2.2.2.2.1
  | ⟨5, _⟩ => t.2.2.2.2.2

private lemma c6Tuple_inj_of_valid {n : ℕ} {t : C6Tuple} (ht : validC6Tuple n t = true) :
    (∀ i : Fin 6, c6TupleAt t i < n) ∧ Function.Injective (c6TupleAt t) := by
  rcases t with ⟨v0, v1, v2, v3, v4, v5⟩
  simp only [validC6Tuple, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h01⟩, h02⟩, h03⟩, h04⟩, h05⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩
  refine ⟨?_, ?_⟩
  · intro i
    rcases i with ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro a b hab
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | exact absurd hab (by assumption)
      | exact absurd hab.symm (by assumption)

private lemma adj_of_evalLit_neg_false {n u v : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Sym2 (Fin n)))
    (hu : u < n) (hv : v < n)
    (hnot : ¬ evalLit (baseAssign n G C) (-(eLit n u v)) = true) :
    G.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hne : eLit n u v ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (eVar_pos n u v))
  rw [evalLit_neg _ hne] at hnot
  have hpos : evalLit (baseAssign n G C) (eLit n u v) = true := by
    cases h : evalLit (baseAssign n G C) (eLit n u v)
    · simp [h] at hnot
    · rfl
  rw [evalLit_eLit_baseAssign G C hu hv, decide_eq_true_eq] at hpos
  exact hpos

/-- Every valid 6-cycle cut clause evaluates to `true` under `baseAssign` of a `C6Free` graph. -/
theorem c6CutClause_sound {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Sym2 (Fin n)))
    (hC6 : C6Free G) {t : C6Tuple} (ht : validC6Tuple n t = true) :
    evalClause (baseAssign n G C) (c6CutClause n t) = true := by
  by_contra hfalse
  have hnot_ex : ¬ ∃ l ∈ c6CutClause n t, evalLit (baseAssign n G C) l = true := by
    intro h
    exact hfalse ((evalClause_iff _ _).mpr h)
  have ⟨hlt, hinj⟩ := c6Tuple_inj_of_valid ht
  rcases t with ⟨v0, v1, v2, v3, v4, v5⟩
  have hv0 : v0 < n := hlt ⟨0, by decide⟩
  have hv1 : v1 < n := hlt ⟨1, by decide⟩
  have hv2 : v2 < n := hlt ⟨2, by decide⟩
  have hv3 : v3 < n := hlt ⟨3, by decide⟩
  have hv4 : v4 < n := hlt ⟨4, by decide⟩
  have hv5 : v5 < n := hlt ⟨5, by decide⟩
  have ha01 : G.Adj ⟨v0, hv0⟩ ⟨v1, hv1⟩ :=
    adj_of_evalLit_neg_false G C hv0 hv1 fun h => hnot_ex ⟨_, by simp [c6CutClause], h⟩
  have ha12 : G.Adj ⟨v1, hv1⟩ ⟨v2, hv2⟩ :=
    adj_of_evalLit_neg_false G C hv1 hv2 fun h => hnot_ex ⟨_, by simp [c6CutClause], h⟩
  have ha23 : G.Adj ⟨v2, hv2⟩ ⟨v3, hv3⟩ :=
    adj_of_evalLit_neg_false G C hv2 hv3 fun h => hnot_ex ⟨_, by simp [c6CutClause], h⟩
  have ha34 : G.Adj ⟨v3, hv3⟩ ⟨v4, hv4⟩ :=
    adj_of_evalLit_neg_false G C hv3 hv4 fun h => hnot_ex ⟨_, by simp [c6CutClause], h⟩
  have ha45 : G.Adj ⟨v4, hv4⟩ ⟨v5, hv5⟩ :=
    adj_of_evalLit_neg_false G C hv4 hv5 fun h => hnot_ex ⟨_, by simp [c6CutClause], h⟩
  have ha50 : G.Adj ⟨v5, hv5⟩ ⟨v0, hv0⟩ :=
    adj_of_evalLit_neg_false G C hv5 hv0 fun h => hnot_ex ⟨_, by simp [c6CutClause], h⟩
  let f : Fin 6 → Fin n := fun i => ⟨c6TupleAt (v0, v1, v2, v3, v4, v5) i, hlt i⟩
  have hf_inj : Function.Injective f := fun a b h => hinj (congrArg Fin.val h)
  have hf_adj : ∀ i : Fin 6, G.Adj (f i) (f ⟨(i.1 + 1) % 6, Nat.mod_lt _ (Fin.pos i)⟩) := by
    intro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha01
    · exact ha12
    · exact ha23
    · exact ha34
    · exact ha45
    · dsimp only [f]
      have hidx0 : (⟨(↑(⟨5, hi⟩ : Fin 6) + 1) % 6, Nat.mod_lt _ (Fin.pos ⟨5, hi⟩)⟩ : Fin 6) = ⟨0, by decide⟩ :=
        Fin.ext (by simp)
      rw [hidx0]
      exact ha50
  exact hC6 ⟨by decide, f, hf_inj, hf_adj⟩

/-- Soundness of a list of valid `C6` cuts under `baseAssign`. -/
theorem c6CutClauses_sound {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Sym2 (Fin n)))
    (hC6 : C6Free G) {cuts : List C6Tuple} (hcuts : cuts.all (validC6Tuple n) = true) :
    evalCNF (baseAssign n G C) (c6CutClauses n cuts) = true := by
  rw [evalCNF_iff]
  rw [List.all_eq_true] at hcuts
  intro c hc
  rcases List.mem_map.mp hc with ⟨t, ht, rfl⟩
  exact c6CutClause_sound G C hC6 (hcuts t ht)

/-! ### 2. DIMACS Header Validity for `cnfC6` -/

theorem cnfC6_valid {n r0 D T : ℕ} {cuts : List C6Tuple}
    (hr0_ge : 2 ≤ r0) (hr0_le : r0 ≤ n) (hcuts : cuts.all (validC6Tuple n) = true) :
    ValidCNF (cnfC6NumVars n r0 D T + 1) (cnfC6 n r0 D T cuts) := by
  have ⟨hle, hbase⟩ := cnfGen_valid (n := n) (r₀ := r0) (D := D) (T := T) hr0_ge hr0_le
  have hpos : 1 ≤ (cnfGen n r0 D T).2 := by unfold baseTop at hle; omega
  have heq : cnfC6NumVars n r0 D T + 1 = (cnfGen n r0 D T).2 := by
    unfold cnfC6NumVars; omega
  rw [heq]
  exact hbase.append ((c6CutClauses_valid hcuts).mono hle)

private theorem cutsD4_bounds_valid :
    cutsD4List.all (fun p => decide (2 ≤ p.2.1 ∧ p.2.1 ≤ p.1)) = true := by
  decide

theorem cutsD4_dimacs_valid :
    cutsD4List.all (fun p =>
      decide (2 ≤ p.2.1 ∧ p.2.1 ≤ p.1) && p.2.2.all (validC6Tuple p.1)) = true := by
  rw [List.all_eq_true]
  intro p hp
  simp only [Bool.and_eq_true]
  exact ⟨List.all_eq_true.mp cutsD4_bounds_valid p hp,
         List.all_eq_true.mp cutsD4List_valid p hp⟩

/-! ### 3. Case Coverage (`casesD4` → `cutsD4List`) & Main Conditional Theorems -/

private theorem casesD4_all_in_cutsD4_bool :
    casesD4.all (fun p => cutsD4List.any fun q => q.1 == p.1 && q.2.1 == p.2) = true := by
  decide

theorem casesD4_covered {n r0 : ℕ} (h : (n, r0) ∈ casesD4) :
    ∃ cuts : List C6Tuple, (n, r0, cuts) ∈ cutsD4List := by
  have hall := List.all_eq_true.mp casesD4_all_in_cutsD4_bool (n, r0) h
  rcases List.any_eq_true.mp hall with ⟨q, hq_mem, hq_eq⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hq_eq
  rcases q with ⟨n', r0', cuts⟩
  dsimp at hq_eq
  rcases hq_eq with ⟨rfl, rfl⟩
  exact ⟨cuts, hq_mem⟩

/-- **Reduction-to-SAT Theorem (`Δ = 4, T = 12`, `C6`-free)**:
    Every `C6`-free finite simple graph `G` with `MaxDegreeLe G 4` containing a strong
    clique `C` of size `≥ 12` yields a case `(n, r0, cuts) ∈ cutsD4List` and a satisfying
    assignment `σ` of `cnfC6 n r0 4 12 cuts`. -/
theorem c6free_4_12_implies_cases_sat {N : ℕ}
    (G : SimpleGraph (Fin N)) (hΔ : Erdos149.MaxDegreeLe G 4)
    (C : Finset (Sym2 (Fin N))) (hC : Erdos149.IsStrongClique G C 12)
    (hC6 : C6Free G) :
    ∃ p ∈ cutsD4List, ∃ σ : ℕ → Bool,
      evalCNF σ (cnfC6 p.1 p.2.1 4 12 p.2.2) = true := by
  obtain ⟨w⟩ := strong_clique_reduction6_c6 (by omega : 1 ≤ 12) G hΔ C hC hC6
  have hmem_cases : (w.n', w.r₀) ∈ casesD4 := lemma4_bounds_4_12 w.toReducedWitness
  obtain ⟨w', hn', hr', hw'C6⟩ :=
    sort_reduced_witness_inv w.toReducedWitness (fun {W} H => C6Free H)
      (fun e h => C6Free.comap_equiv e h) w.hC6Free
  have hmem_cases' : (w'.n', w'.r₀) ∈ casesD4 := by rw [hn', hr']; exact hmem_cases
  obtain ⟨cuts, hp_mem⟩ := casesD4_covered hmem_cases'
  have hvalid_cuts : cuts.all (validC6Tuple w'.n') = true := by
    have hall := List.all_eq_true.mp cutsD4List_valid (w'.n', w'.r₀, cuts) hp_mem
    exact hall
  obtain ⟨σ, hagree, hbase_sat⟩ := sorted_witness_sat_cnfGen_base w'
  have hcuts_base : evalCNF (baseAssign w'.n' w'.G' w'.C') (c6CutClauses w'.n' cuts) = true :=
    c6CutClauses_sound w'.G' w'.C' hw'C6 hvalid_cuts
  have hcuts_sat : evalCNF σ (c6CutClauses w'.n' cuts) = true := by
    rw [evalCNF_congr_lt (c6CutClauses_valid hvalid_cuts) hagree]
    exact hcuts_base
  refine ⟨(w'.n', w'.r₀, cuts), hp_mem, σ, ?_⟩
  unfold cnfC6
  rw [evalCNF_append, hbase_sat, hcuts_sat]
  rfl

/-- **Main Conditional `Δ = 4` Theorem (`Erdos149` / `C6Free`)**:
    Assuming external UNSAT of all 34 static CNFs emitted by `EmitC6.lean`,
    every `C6`-free finite simple graph with `MaxDegreeLe G 4` has no strong clique of size `≥ 12`
    (i.e. `ω_S(G) ≤ 11`). -/
theorem c6free_strong_clique_deg4_conditional
    (hUNSAT : ∀ p ∈ cutsD4List, ∀ σ : ℕ → Bool,
      evalCNF σ (cnfC6 p.1 p.2.1 4 12 p.2.2) = false)
    {N : ℕ} (G : SimpleGraph (Fin N)) (hΔ : Erdos149.MaxDegreeLe G 4)
    (C : Finset (Sym2 (Fin N))) (hC : Erdos149.IsStrongClique G C 12)
    (hC6 : C6Free G) : False := by
  obtain ⟨p, hp, σ, hsat⟩ := c6free_4_12_implies_cases_sat G hΔ C hC hC6
  have hf := hUNSAT p hp σ
  rw [hf] at hsat
  exact Bool.false_ne_true hsat

/-- Mathlib-stated conditional sharp upper bound `ω(L(G)²) ≤ 11` for finite `C6`-free graphs
    of maximum degree `≤ 4` (using Mathlib's `SimpleGraph.maxDegree`, `SimpleGraph.lineGraph.edist ≤ 2`,
    and `SimpleGraph.Walk.IsCycle`). -/
theorem c6free_strong_clique_bound_deg4_mathlib
    (hUNSAT : ∀ p ∈ cutsD4List, ∀ σ : ℕ → Bool,
      evalCNF σ (cnfC6 p.1 p.2.1 4 12 p.2.2) = false)
    {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 4)
    (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 11 := by
  by_contra hge
  have h12 : 12 ≤ C.card := by omega
  have hC_math : STRC6.IsStrongCliqueMathlib G C 12 := ⟨h12, hC_edges, hC_strong⟩
  have hC_erd : Erdos149.IsStrongClique G C 12 := isStrongCliqueMathlib_to_erdos G C 12 hC_math
  have hC6' : C6Free G := (c6Free_iff_no_walk_isCycle G).mpr hC6
  exact c6free_strong_clique_deg4_conditional hUNSAT G (maxDegree_le_to_erdos G hΔ) C hC_erd hC6'

#print axioms cutsD4_dimacs_valid
#print axioms cnfC6_valid
#print axioms casesD4_covered
#print axioms c6free_4_12_implies_cases_sat
#print axioms c6free_strong_clique_deg4_conditional
#print axioms c6free_strong_clique_bound_deg4_mathlib

end Erdos149
