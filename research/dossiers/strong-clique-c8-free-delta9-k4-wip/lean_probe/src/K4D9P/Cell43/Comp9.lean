module

public import K4D9P.Cell43.Comp

/-!
K4D9P.Cell43.Comp9 — shape of `H − U` in the (4,3) cell at Δ = 9 (phase B1 link; native, Neon review pending). Mathlib + KGen.
`comp_shape9`: if `T = compHalfSum H U = 3` and `≥ 10` edges of `C` avoid `U`, then either the non-isolated vertices
`Wset C U` number `≤ 7` (one component with t = 3, or components with t = 2 + 1 of sizes 5 + 2), or there are disjoint
`A, B` outside `U` with |A| = 5, |B| = 3, no C-edge between them and `Wset C U ⊆ A ∪ B` (sizes 5 + 3; no completeness, unlike
Δ = 10's K₅ + K₃). Components with t ≤ 1 everywhere carry ≤ 9 edges; a t = 2 component of size 4 carries ≤ 6 + 3 = 9.
-/

@[expose] public section
namespace K4D9P.Cell43
open scoped Classical
open SimpleGraph KGen

variable {V : Type*} [Fintype V]

section
variable (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)

local notation "DD" => delGraph (edgeInducedGraph G C hC) U

theorem comp_shape9 (hT : compHalfSum (edgeInducedGraph G C hC) U = 3)
    (hE : 10 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card) :
    (Wset C U).card ≤ 7 ∨ ∃ A B : Finset V, A.card = 5 ∧ B.card = 3 ∧ (∀ a ∈ A, a ∉ U) ∧ (∀ b ∈ B, b ∉ U) ∧
      (∀ a ∈ A, ∀ b ∈ B, a ≠ b) ∧ (∀ a ∈ A, ∀ b ∈ B, s(a, b) ∉ C) ∧ Wset C U ⊆ A ∪ B := by
  have hEd : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ ∑ c : (DD).ConnectedComponent, ((DD).induce c.supp).edgeFinset.card :=
    (avoid_le_del G C hC U).trans (card_edgeFinset_delGraph_eq_sum_components (edgeInducedGraph G C hC) U).le
  have hTs : ∑ c : (DD).ConnectedComponent, c.supp.ncard / 2 = 3 := hT
  have htle : ∀ c : (DD).ConnectedComponent, c.supp.ncard / 2 ≤ 3 := fun c => by
    have := Finset.single_le_sum (f := fun c : (DD).ConnectedComponent => c.supp.ncard / 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega
  have hec : ∀ c : (DD).ConnectedComponent, ((DD).induce c.supp).edgeFinset.card ≤
      (c.supp.ncard / 2) * (2 * (c.supp.ncard / 2) + 1) := fun c =>
    (ec_le_choose G C hC U c).trans (choose_two_le_half _)
  have hzero : ∀ c : (DD).ConnectedComponent, c.supp.ncard / 2 = 0 → ((DD).induce c.supp).edgeFinset.card = 0 := by
    intro c h; have := hec c; rw [h] at this; omega
  -- a vertex of `Wset` lies in a component carrying an edge
  have hWc : ∀ v ∈ Wset C U, ∃ hv : v ∈ ((⊤ : (edgeInducedGraph G C hC).Subgraph).deleteVerts (U : Set V)).verts,
      1 ≤ ((DD).induce ((DD).connectedComponentMk ⟨v, hv⟩).supp).edgeFinset.card := by
    intro v hv
    obtain ⟨hvU, w, hwU, hvw⟩ := (Finset.mem_filter.1 hv).2
    have hv' := (del_mem G C hC U).2 hvU
    have hw' := (del_mem G C hC U).2 hwU
    exact ⟨hv', ec_pos G C hC U ((del_adj G C hC U (x := ⟨v, hv'⟩) (y := ⟨w, hw'⟩)).2 hvw)⟩
  have hmemc : ∀ v (hv : v ∈ ((⊤ : (edgeInducedGraph G C hC).Subgraph).deleteVerts (U : Set V)).verts),
      v ∈ cset G C hC U ((DD).connectedComponentMk ⟨v, hv⟩) := by
    intro v hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, by simp [ConnectedComponent.mem_supp_iff]⟩
  have hdisjU : ∀ c : (DD).ConnectedComponent, ∀ a ∈ cset G C hC U c, a ∉ U := by
    intro c a ha
    obtain ⟨ha1, -⟩ := (Finset.mem_filter.1 ha).2
    exact (del_mem G C hC U).1 ha1
  by_cases h3 : ∃ c0 : (DD).ConnectedComponent, c0.supp.ncard / 2 = 3
  · left
    obtain ⟨c0, hc0⟩ := h3
    have hrest := Finset.add_sum_erase Finset.univ (fun c : (DD).ConnectedComponent => c.supp.ncard / 2)
      (Finset.mem_univ c0)
    have hsub : Wset C U ⊆ cset G C hC U c0 := by
      intro v hv
      obtain ⟨hv', hp⟩ := hWc v hv
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hv', ?_⟩
      rw [ConnectedComponent.mem_supp_iff]
      by_contra hne
      have hmem : (DD).connectedComponentMk ⟨v, hv'⟩ ∈ Finset.univ.erase c0 := Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩
      have := Finset.single_le_sum (f := fun c : (DD).ConnectedComponent => c.supp.ncard / 2)
        (fun _ _ => Nat.zero_le _) hmem
      try simp only at this hrest
      have h0 := hzero ((DD).connectedComponentMk ⟨v, hv'⟩) (by omega)
      omega
    have := Finset.card_le_card hsub
    rw [cset_card] at this
    omega
  · by_cases h2 : ∃ c0 : (DD).ConnectedComponent, c0.supp.ncard / 2 = 2
    · obtain ⟨c0, hc0⟩ := h2
      have hr0 := Finset.add_sum_erase Finset.univ (fun c : (DD).ConnectedComponent => c.supp.ncard / 2)
        (Finset.mem_univ c0)
      try simp only at hr0
      have hex : ∃ c1 ∈ Finset.univ.erase c0, 1 ≤ c1.supp.ncard / 2 := by
        by_contra hno
        push Not at hno
        have : ∑ c ∈ Finset.univ.erase c0, c.supp.ncard / 2 = 0 :=
          Finset.sum_eq_zero fun c hc => by have := hno c hc; omega
        omega
      obtain ⟨c1, hc1m, hc1⟩ := hex
      have hr1 := Finset.add_sum_erase (Finset.univ.erase c0) (fun c : (DD).ConnectedComponent => c.supp.ncard / 2) hc1m
      try simp only at hr1
      have hc1' : c1.supp.ncard / 2 = 1 := by omega
      have hrest0 : ∀ c ∈ (Finset.univ.erase c0).erase c1, ((DD).induce c.supp).edgeFinset.card = 0 := by
        intro c hc
        have := Finset.single_le_sum (f := fun c : (DD).ConnectedComponent => c.supp.ncard / 2)
          (fun _ _ => Nat.zero_le _) hc
        try simp only at this
        exact hzero c (by omega)
      have he0 := Finset.add_sum_erase Finset.univ (fun c : (DD).ConnectedComponent => ((DD).induce c.supp).edgeFinset.card)
        (Finset.mem_univ c0)
      have he1 := Finset.add_sum_erase (Finset.univ.erase c0)
        (fun c : (DD).ConnectedComponent => ((DD).induce c.supp).edgeFinset.card) hc1m
      have he2 : ∑ c ∈ (Finset.univ.erase c0).erase c1, ((DD).induce c.supp).edgeFinset.card = 0 :=
        Finset.sum_eq_zero hrest0
      try simp only at he0 he1
      have hb0 := ec_le_choose G C hC U c0
      have hb1 := ec_le_choose G C hC U c1
      have hn0 : c0.supp.ncard = 4 ∨ c0.supp.ncard = 5 := by omega
      have hn1 : c1.supp.ncard = 2 ∨ c1.supp.ncard = 3 := by omega
      have hn0' : c0.supp.ncard = 5 := by
        rcases hn0 with h | h
        · rw [h] at hb0
          rcases hn1 with h' | h' <;> rw [h'] at hb1 <;> simp [Nat.choose] at hb0 hb1 <;> omega
        · exact h
      have hne01 : c1 ≠ c0 := (Finset.mem_erase.1 hc1m).1
      have hsub : Wset C U ⊆ cset G C hC U c0 ∪ cset G C hC U c1 := by
        intro v hv
        obtain ⟨hv', hp⟩ := hWc v hv
        by_cases hk0 : (DD).connectedComponentMk ⟨v, hv'⟩ = c0
        · exact Finset.mem_union_left _ (hk0 ▸ hmemc v hv')
        by_cases hk1 : (DD).connectedComponentMk ⟨v, hv'⟩ = c1
        · exact Finset.mem_union_right _ (hk1 ▸ hmemc v hv')
        have hz := hrest0 _ (Finset.mem_erase.2 ⟨hk1, Finset.mem_erase.2 ⟨hk0, Finset.mem_univ _⟩⟩)
        omega
      rcases hn1 with hn1' | hn1'
      · left
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [cset_card, cset_card, hn0', hn1'] at this
        omega
      · right
        refine ⟨cset G C hC U c0, cset G C hC U c1, by rw [cset_card, hn0'], by rw [cset_card, hn1'],
          hdisjU c0, hdisjU c1, ?_, ?_, hsub⟩
        · intro a ha b hb hab
          subst hab
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
          obtain ⟨h1', h2'⟩ := (Finset.mem_filter.1 hb).2
          rw [ConnectedComponent.mem_supp_iff] at h2 h2'
          exact hne01 (h2'.symm.trans h2)
        · intro a ha b hb hab
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
          obtain ⟨h1', h2'⟩ := (Finset.mem_filter.1 hb).2
          rw [ConnectedComponent.mem_supp_iff] at h2 h2'
          have hadj : (DD).Adj ⟨a, h1⟩ ⟨b, h1'⟩ := (del_adj G C hC U).2 hab
          have := ConnectedComponent.connectedComponentMk_eq_of_adj hadj
          exact hne01 (h2'.symm.trans (this.symm.trans h2))
    · exfalso
      push Not at h2 h3
      have hle : ∑ c : (DD).ConnectedComponent, ((DD).induce c.supp).edgeFinset.card ≤
          ∑ c : (DD).ConnectedComponent, (c.supp.ncard / 2) * 3 := by
        refine Finset.sum_le_sum fun c _ => ?_
        have := hec c
        have h1 : c.supp.ncard / 2 ≤ 1 := by have := htle c; have := h2 c; have := h3 c; omega
        rcases (by omega : c.supp.ncard / 2 = 0 ∨ c.supp.ncard / 2 = 1) with h | h <;> rw [h] at this ⊢ <;> omega
      rw [← Finset.sum_mul, hTs] at hle
      omega

end
end K4D9P.Cell43
end
