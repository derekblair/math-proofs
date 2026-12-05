module

public import K4D9P.Cell43.Comp
public import K4D9P.Cell43.Count

/-!
K4D9W61.Comp — component bounds for `H − U` at T = 1, 2 (cells (6,1) and (5,2) at Δ = 9; native, Neon review pending).
Stated in the classical-instance setting of `K4D9P.Cell43.Comp` (no `DecidableEq V` / `DecidableRel` in scope, so the
component `Fintype` instance matches the one inside `compHalfSum`).
* `wset_le3`: T = 1 ⇒ |Wset| ≤ 3 (one component with t = 1, of size ≤ 3; all others edgeless).
* `wset_le6`: T = 2 ⇒ |Wset| ≤ 6 (each component meeting Wset has t ≥ 1 and size ≤ 2t + 1 ≤ 3t).
* `comp_shape7`: T = 2 and ≥ 7 avoiding edges ⇒ |Wset| ≤ 5 (`K4D9P.Cell43.comp_shape9_2` with 10 → 7: the t ≤ 1
  components carry ≤ 6 edges, a t = 2 component of size 4 carries ≤ 6).
-/

@[expose] public section
namespace K4D9W61.Comp
open scoped Classical
open SimpleGraph KGen K4D9P.Cell43

variable {V : Type*} [Fintype V]

section
variable (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)

local notation "DD" => delGraph (edgeInducedGraph G C hC) U

theorem wset_le3 (hT : compHalfSum (edgeInducedGraph G C hC) U = 1) : (Wset C U).card ≤ 3 := by
  have hTs : ∑ c : (DD).ConnectedComponent, c.supp.ncard / 2 = 1 := hT
  have hec : ∀ c : (DD).ConnectedComponent, ((DD).induce c.supp).edgeFinset.card ≤
      (c.supp.ncard / 2) * (2 * (c.supp.ncard / 2) + 1) := fun c =>
    (ec_le_choose G C hC U c).trans (choose_two_le_half _)
  have hzero : ∀ c : (DD).ConnectedComponent, c.supp.ncard / 2 = 0 → ((DD).induce c.supp).edgeFinset.card = 0 := by
    intro c h; have := hec c; rw [h] at this; omega
  have h1 : ∃ c0 : (DD).ConnectedComponent, c0.supp.ncard / 2 = 1 := by
    by_contra hno
    push Not at hno
    have hle : ∀ c : (DD).ConnectedComponent, c.supp.ncard / 2 ≤ 1 := fun c => by
      have := Finset.single_le_sum (f := fun c : (DD).ConnectedComponent => c.supp.ncard / 2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      omega
    have : ∑ c : (DD).ConnectedComponent, c.supp.ncard / 2 = 0 :=
      Finset.sum_eq_zero fun c _ => by have := hle c; have := hno c; omega
    omega
  obtain ⟨c0, hc0⟩ := h1
  have hrest := Finset.add_sum_erase Finset.univ (fun c : (DD).ConnectedComponent => c.supp.ncard / 2)
    (Finset.mem_univ c0)
  have hsub : Wset C U ⊆ cset G C hC U c0 := by
    intro v hv
    obtain ⟨hvU, w, hwU, hvw⟩ := mem_Wset.1 hv
    have hv' := (del_mem G C hC U).2 hvU
    have hw' := (del_mem G C hC U).2 hwU
    have hadj : (DD).Adj ⟨v, hv'⟩ ⟨w, hw'⟩ := (del_adj G C hC U).2 hvw
    have hp := ec_pos G C hC U hadj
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

theorem wset_le6 (hT : compHalfSum (edgeInducedGraph G C hC) U = 2) : (Wset C U).card ≤ 6 := by
  have hTs : ∑ c : (DD).ConnectedComponent, c.supp.ncard / 2 = 2 := hT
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
  have hsub : Wset C U ⊆ Finset.univ.biUnion (fun c : (DD).ConnectedComponent => Wset C U ∩ cset G C hC U c) := by
    intro v hv
    obtain ⟨hv', _⟩ := hWc v hv
    refine Finset.mem_biUnion.2 ⟨(DD).connectedComponentMk ⟨v, hv'⟩, Finset.mem_univ _, Finset.mem_inter.2 ⟨hv, ?_⟩⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hv', ?_⟩
    rw [ConnectedComponent.mem_supp_iff]
  have hterm : ∀ c : (DD).ConnectedComponent, (Wset C U ∩ cset G C hC U c).card ≤ 3 * (c.supp.ncard / 2) := by
    intro c
    by_cases hne : (Wset C U ∩ cset G C hC U c).Nonempty
    · obtain ⟨v, hv⟩ := hne
      obtain ⟨hvW, hvc⟩ := Finset.mem_inter.1 hv
      obtain ⟨hv', hp⟩ := hWc v hvW
      obtain ⟨hv'', hvs⟩ := (Finset.mem_filter.1 hvc).2
      rw [ConnectedComponent.mem_supp_iff] at hvs
      have hcc : (DD).connectedComponentMk ⟨v, hv'⟩ = c := hvs
      rw [hcc] at hp
      have h1 : 1 ≤ c.supp.ncard / 2 := by
        by_contra h0
        have := hzero c (by omega)
        omega
      have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := Wset C U) (s₂ := cset G C hC U c))
      rw [cset_card] at hle
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset (DD).ConnectedComponent)) => hterm c)
  rw [← Finset.mul_sum, hTs] at h2
  omega

theorem comp_shape7 (hT : compHalfSum (edgeInducedGraph G C hC) U = 2)
    (hE : 7 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card) : (Wset C U).card ≤ 5 := by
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
end K4D9W61.Comp
end
