module

public import K4D9P.Cell43.Comp

/-!
K4D9P.Cell42.Comp — shape of `H − U` in the (4,2) cell at Δ = 9 (phase B5; native, Neon review pending). Mathlib + KGen.
`comp_shape9_2`: if `T = compHalfSum H U = 2` and `≥ 10` edges of `C` avoid `U`, then `|Wset C U| ≤ 5`: a component with
t = 2 has size 4 (≤ 6 edges, all others edgeless) or 5; all components with t ≤ 1 carry ≤ 3 · 2 = 6 edges. Adapted from
`K4D9P.Cell43.comp_shape9`.
-/

@[expose] public section
namespace K4D9P.Cell43
open scoped Classical
open SimpleGraph KGen

variable {V : Type*} [Fintype V]

section
variable (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)

local notation "DD" => delGraph (edgeInducedGraph G C hC) U

theorem comp_shape9_2 (hT : compHalfSum (edgeInducedGraph G C hC) U = 2)
    (hE : 10 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card) : (Wset C U).card ≤ 5 := by
  have hEd : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ ∑ c : (DD).ConnectedComponent, ((DD).induce c.supp).edgeFinset.card :=
    (avoid_le_del G C hC U).trans (card_edgeFinset_delGraph_eq_sum_components (edgeInducedGraph G C hC) U).le
  have hTs : ∑ c : (DD).ConnectedComponent, c.supp.ncard / 2 = 2 := hT
  have htle : ∀ c : (DD).ConnectedComponent, c.supp.ncard / 2 ≤ 2 := fun c => by
    have := Finset.single_le_sum (f := fun c : (DD).ConnectedComponent => c.supp.ncard / 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega
  have hec : ∀ c : (DD).ConnectedComponent, ((DD).induce c.supp).edgeFinset.card ≤
      (c.supp.ncard / 2) * (2 * (c.supp.ncard / 2) + 1) := fun c =>
    (ec_le_choose G C hC U c).trans (choose_two_le_half _)
  have hzero : ∀ c : (DD).ConnectedComponent, c.supp.ncard / 2 = 0 → ((DD).induce c.supp).edgeFinset.card = 0 := by
    intro c h; have := hec c; rw [h] at this; omega
  have hWc : ∀ v ∈ Wset C U, ∃ hv : v ∈ ((⊤ : (edgeInducedGraph G C hC).Subgraph).deleteVerts (U : Set V)).verts,
      1 ≤ ((DD).induce ((DD).connectedComponentMk ⟨v, hv⟩).supp).edgeFinset.card := by
    intro v hv
    obtain ⟨hvU, w, hwU, hvw⟩ := (Finset.mem_filter.1 hv).2
    have hv' := (del_mem G C hC U).2 hvU
    have hw' := (del_mem G C hC U).2 hwU
    exact ⟨hv', ec_pos G C hC U ((del_adj G C hC U (x := ⟨v, hv'⟩) (y := ⟨w, hw'⟩)).2 hvw)⟩
  by_cases h2 : ∃ c0 : (DD).ConnectedComponent, c0.supp.ncard / 2 = 2
  · obtain ⟨c0, hc0⟩ := h2
    have hrest := Finset.add_sum_erase Finset.univ (fun c : (DD).ConnectedComponent => c.supp.ncard / 2)
      (Finset.mem_univ c0)
    try simp only at hrest
    have hrest0 : ∀ c ∈ Finset.univ.erase c0, ((DD).induce c.supp).edgeFinset.card = 0 := by
      intro c hc
      have := Finset.single_le_sum (f := fun c : (DD).ConnectedComponent => c.supp.ncard / 2)
        (fun _ _ => Nat.zero_le _) hc
      try simp only at this
      exact hzero c (by omega)
    have hsub : Wset C U ⊆ cset G C hC U c0 := by
      intro v hv
      obtain ⟨hv', hp⟩ := hWc v hv
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hv', ?_⟩
      rw [ConnectedComponent.mem_supp_iff]
      by_contra hne
      have h0 := hrest0 ((DD).connectedComponentMk ⟨v, hv'⟩) (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
      omega
    have he0 := Finset.add_sum_erase Finset.univ (fun c : (DD).ConnectedComponent => ((DD).induce c.supp).edgeFinset.card)
      (Finset.mem_univ c0)
    have he1 : ∑ c ∈ Finset.univ.erase c0, ((DD).induce c.supp).edgeFinset.card = 0 := Finset.sum_eq_zero hrest0
    try simp only at he0
    have hb0 := ec_le_choose G C hC U c0
    have hn0 : c0.supp.ncard = 4 ∨ c0.supp.ncard = 5 := by omega
    have hn0' : c0.supp.ncard = 5 := by
      rcases hn0 with h | h
      · rw [h] at hb0; simp [Nat.choose] at hb0; omega
      · exact h
    have := Finset.card_le_card hsub
    rw [cset_card] at this
    omega
  · exfalso
    push Not at h2
    have hle : ∑ c : (DD).ConnectedComponent, ((DD).induce c.supp).edgeFinset.card ≤
        ∑ c : (DD).ConnectedComponent, (c.supp.ncard / 2) * 3 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have := hec c
      have h1 : c.supp.ncard / 2 ≤ 1 := by have := htle c; have := h2 c; omega
      rcases (by omega : c.supp.ncard / 2 = 0 ∨ c.supp.ncard / 2 = 1) with h | h <;> rw [h] at this ⊢ <;> omega
    rw [← Finset.sum_mul, hTs] at hle
    omega

end
end K4D9P.Cell43
end
