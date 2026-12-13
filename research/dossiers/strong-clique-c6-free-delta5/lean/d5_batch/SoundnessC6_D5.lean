/-
  `SoundnessC6_D5.lean`: Full end-to-end formal soundness & sharpness bridge for `Δ = 5, T = 16`:
  - `cnfD5List_valid`: every leaf CNF in `leavesD5List` (`180` leaves covering `59` cells) is DIMACS-valid
  - `c6free_5_16_implies_cases_sat`: any `C6Free` counterexample with `Δ ≤ 5`, `ω_S ≥ 16` forces some leaf in `leavesD5List` to be SAT
  - `c6free_strong_clique_bound_deg5_conditional` & `c6free_strong_clique_bound_deg5_mathlib`: conditional on external LRAT/CakeML `UNSAT` certificates for all 180 leaves, `C.card ≤ 15`
  - `hairyK5_sharpness`: re-exports verified `10`-vertex hairy `K_5` lower bound (`ω_S = 15`).
-/

import LeavesD5
import HairyK5

namespace Erdos149

open SimpleGraph

theorem cnfD5List_valid :
    ∀ p ∈ leavesD5List, ValidCNF (cnfD5NumVars p + 1) (cnfD5 p) := by
  intro p hp
  have ⟨h1, h2, h3⟩ := leavesD5List_valid_params p hp
  exact cnfD5_valid h1 h2 h3

theorem c6free_5_16_implies_cases_sat
    {N : ℕ} (G : SimpleGraph (Fin N)) (hΔ : Erdos149.MaxDegreeLe G 5)
    (C : Finset (Sym2 (Fin N))) (hC : Erdos149.IsStrongClique G C 16)
    (hC6 : C6Free G) :
    ∃ p ∈ leavesD5List, ∃ σ : ℕ → Bool, evalCNF σ (cnfD5 p) = true := by
  rcases c6free_d5_reduce_and_sort_unordered G hΔ C hC hC6 with
    ⟨sw, hcases, hprof, hr9, hC6'⟩
  rcases leavesD5List_covered sw hcases hprof hr9 with ⟨p, hp_mem, hp_compat⟩
  exact ⟨p, hp_mem, cnfD5_sat_of_sorted sw hC6' p hp_compat⟩

theorem c6free_strong_clique_bound_deg5_conditional
    (hUNSAT : ∀ p ∈ leavesD5List, ∀ σ : ℕ → Bool, evalCNF σ (cnfD5 p) = false)
    {N : ℕ} (G : SimpleGraph (Fin N)) (hΔ : Erdos149.MaxDegreeLe G 5)
    (C : Finset (Sym2 (Fin N))) (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ e₁ ∈ C, ∀ e₂ ∈ C, Erdos149.StrongAdj G e₁ e₂)
    (hC6 : C6Free G) :
    C.card ≤ 15 := by
  by_contra hgt
  have hcard16 : 16 ≤ C.card := by omega
  have hC : Erdos149.IsStrongClique G C 16 := ⟨hcard16, hC_edges, hC_strong⟩
  rcases c6free_5_16_implies_cases_sat G hΔ C hC hC6 with ⟨p, hp, σ, hsat⟩
  have hunsat := hUNSAT p hp σ
  simp [hunsat] at hsat

private lemma strongAdj_of_lineGraph_edist_le_two
    {N : ℕ} (G : SimpleGraph (Fin N))
    {e₁ e₂ : Sym2 (Fin N)} (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet)
    (hed : G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    Erdos149.StrongAdj G e₁ e₂ := by
  have hne_top : G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≠ ⊤ := by
    intro htop
    rw [htop] at hed
    exact not_le_of_gt (WithTop.coe_lt_top (2 : ℕ)) hed
  rcases SimpleGraph.exists_walk_of_edist_ne_top hne_top with ⟨p, hp_len⟩
  have hlen : p.length ≤ 2 := by
    have : (p.length : ℕ∞) ≤ 2 := hp_len ▸ hed
    exact Nat.cast_le.mp this
  match p with
  | SimpleGraph.Walk.nil =>
    rcases Quot.exists_rep e₁ with ⟨⟨a, b⟩, rfl⟩
    exact ⟨a, a, Sym2.mem_mk_left a b, Sym2.mem_mk_left a b, Or.inl rfl⟩
  | SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil =>
    rcases hadj with ⟨_, x, hx1, hx2⟩
    exact ⟨x, x, hx1, hx2, Or.inl rfl⟩
  | @SimpleGraph.Walk.cons _ _ _ eMid _ h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil) =>
    rcases h1 with ⟨_, x, hx1, hxMid⟩
    rcases h2 with ⟨_, y, hyMid, hy2⟩
    by_cases hxy : x = y
    · exact ⟨x, x, hx1, hxy ▸ hy2, Or.inl rfl⟩
    · have hadj_xy : G.Adj x y := by
        have hmem_e : (eMid : Sym2 (Fin N)) ∈ G.edgeSet := eMid.2
        have heq : (eMid : Sym2 (Fin N)) = s(x, y) :=
          (Sym2.mem_and_mem_iff hxy).mp ⟨hxMid, hyMid⟩
        rw [heq] at hmem_e
        exact G.mem_edgeSet.mp hmem_e
      exact ⟨x, y, hx1, hy2, Or.inr hadj_xy⟩
  | SimpleGraph.Walk.cons _ (SimpleGraph.Walk.cons _ (SimpleGraph.Walk.cons _ _)) =>
    simp [SimpleGraph.Walk.length] at hlen

private lemma c6Free_of_no_isCycle6
    {N : ℕ} (G : SimpleGraph (Fin N))
    (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6) :
    C6Free G := by
  intro ⟨_, f, hf_inj, hf_adj⟩
  have h01 : G.Adj (f 0) (f 1) := hf_adj 0
  have h12 : G.Adj (f 1) (f 2) := hf_adj 1
  have h23 : G.Adj (f 2) (f 3) := hf_adj 2
  have h34 : G.Adj (f 3) (f 4) := hf_adj 3
  have h45 : G.Adj (f 4) (f 5) := hf_adj 4
  have h50 : G.Adj (f 5) (f 0) := hf_adj 5
  let p : G.Walk (f 0) (f 0) :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h45 (Walk.cons h50 Walk.nil)))))
  apply hC6
  refine ⟨f 0, p, ?_, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [p, hf_inj.eq_iff]
  · simp [p]
  · simp [p, hf_inj.eq_iff]

theorem c6free_strong_clique_bound_deg5_mathlib
    (hUNSAT : ∀ p ∈ leavesD5List, ∀ σ : ℕ → Bool, evalCNF σ (cnfD5 p) = false)
    {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 5)
    (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 15 := by
  refine c6free_strong_clique_bound_deg5_conditional hUNSAT G
    (fun v => ?_) C hC_edges ?_ (c6Free_of_no_isCycle6 G hC6)
  · convert le_trans (G.degree_le_maxDegree v) hΔ <;> rfl
  · intro e₁ he₁ e₂ he₂
    exact strongAdj_of_lineGraph_edist_le_two G
      (hC_edges e₁ he₁) (hC_edges e₂ he₂) (hC_strong e₁ he₁ e₂ he₂ (hC_edges e₁ he₁) (hC_edges e₂ he₂))

theorem hairyK5_sharpness :
    hairyK5Edges.card = 15 ∧
    hairyK5.maxDegree ≤ 5 ∧
    STRC6.IsStrongCliqueMathlib hairyK5 hairyK5Edges 15 ∧
    ¬ ∃ (u : Fin 10) (p : hairyK5.Walk u u), p.IsCycle ∧ p.length = 6 :=
  ⟨hairyK5Edges_card, hairyK5_maxDegree, hairyK5_strongClique, hairyK5_c6Free⟩

end Erdos149

#print axioms Erdos149.cnfD5List_valid
#print axioms Erdos149.c6free_5_16_implies_cases_sat
#print axioms Erdos149.c6free_strong_clique_bound_deg5_conditional
#print axioms Erdos149.c6free_strong_clique_bound_deg5_mathlib
#print axioms Erdos149.hairyK5_sharpness
