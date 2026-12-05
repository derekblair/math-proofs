module

public import KGen.UnifiedAccounting

/-!
K4D9P.Cell43.Comp — shape of `H − U` in the (4,3) cell (bridge item B5; Δ = 9 port of K4D10G.Cell43.Comp for phase B1; native, Neon review pending). Mathlib + KGen.
`comp_shape`: if `T = compHalfSum H U = 3` and `≥ 13` edges of `C` avoid `U`, then either the non-isolated vertices
`Wset C U` of `H − U` number `≤ 7` (one component with `t = 3`), or `H − U` is `K₅ + K₃` plus isolated vertices
(`t = 2 + 1`, both components complete, exactly 13 edges). Otherwise (`t ≤ 1` everywhere) `e(H − U) ≤ 9`.
-/

@[expose] public section
namespace K4D9P.Cell43
open scoped Classical
open SimpleGraph KGen

variable {V : Type*} [Fintype V]

/-- non-isolated vertices of `H − U` -/
noncomputable def Wset (C : Finset (Sym2 V)) (U : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∉ U ∧ ∃ w, w ∉ U ∧ s(v, w) ∈ C

theorem mem_Wset {C : Finset (Sym2 V)} {U : Finset V} {v : V} :
    v ∈ Wset C U ↔ v ∉ U ∧ ∃ w, w ∉ U ∧ s(v, w) ∈ C := by
  simp [Wset]

theorem choose_two_le_half (n : ℕ) : n.choose 2 ≤ (n / 2) * (2 * (n / 2) + 1) := by
  have h := Nat.choose_le_choose 2 (show n ≤ 2 * (n / 2) + 1 by omega)
  rw [Nat.choose_two_right] at h ⊢
  have hid : (2 * (n / 2) + 1) * (2 * (n / 2) + 1 - 1) = 2 * ((n / 2) * (2 * (n / 2) + 1)) := by
    rw [Nat.add_sub_cancel, Nat.mul_comm, Nat.mul_assoc]
  rw [Nat.choose_two_right, hid, Nat.mul_div_cancel_left _ (by decide)] at h
  exact h

theorem complete_of_card {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (h : J.edgeFinset.card = (Fintype.card W).choose 2) : ∀ a b : W, a ≠ b → J.Adj a b := by
  intro a b hab
  by_contra hn
  have hsub : J.edgeFinset ⊆ (⊤ : SimpleGraph W).edgeFinset.erase s(a, b) := by
    intro x hx
    refine Finset.mem_erase.2 ⟨fun he => hn ?_, ?_⟩
    · rw [he, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hx; exact hx
    · rw [SimpleGraph.mem_edgeFinset] at hx ⊢
      exact J.edgeSet_mono le_top hx
  have hmem : s(a, b) ∈ (⊤ : SimpleGraph W).edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hab
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h1
  have h2 : 0 < (Fintype.card W).choose 2 := by
    have : 2 ≤ Fintype.card W := by
      have := Finset.card_le_univ ({a, b} : Finset W)
      rw [Finset.card_pair hab] at this; exact this
    exact Nat.choose_pos this
  omega

section
variable (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)

local notation "DD" => delGraph (edgeInducedGraph G C hC) U

theorem ec_le_choose (c : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent) :
    ((delGraph (edgeInducedGraph G C hC) U).induce c.supp).edgeFinset.card ≤ c.supp.ncard.choose 2 := by
  have hch := ((delGraph (edgeInducedGraph G C hC) U).induce c.supp).card_edgeFinset_le_card_choose_two
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at hch
  exact hch

/-- vertices of a component, as a finset of `V` -/
noncomputable def cset (c : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent) : Finset V :=
  Finset.univ.filter fun v => ∃ hv : v ∈ ((⊤ : (edgeInducedGraph G C hC).Subgraph).deleteVerts (U : Set V)).verts,
    (⟨v, hv⟩ : ((⊤ : (edgeInducedGraph G C hC).Subgraph).deleteVerts (U : Set V)).verts) ∈ c.supp

theorem cset_card (c : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent) :
    (cset G C hC U c).card = c.supp.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  symm
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2, by simpa using hx⟩
  · intro x _ y _ h; exact Subtype.ext h
  · intro v hv
    obtain ⟨hv', hc⟩ := (Finset.mem_filter.1 hv).2
    exact ⟨⟨v, hv'⟩, by simpa using hc, rfl⟩

theorem del_mem {v : V} : v ∈ ((⊤ : (edgeInducedGraph G C hC).Subgraph).deleteVerts (U : Set V)).verts ↔ v ∉ U := by
  simp [SimpleGraph.Subgraph.deleteVerts]

theorem del_adj {x y : ((⊤ : (edgeInducedGraph G C hC).Subgraph).deleteVerts (U : Set V)).verts} :
    (delGraph (edgeInducedGraph G C hC) U).Adj x y ↔ s(x.1, y.1) ∈ C := by
  have hx := (del_mem G C hC U).1 x.2
  have hy := (del_mem G C hC U).1 y.2
  rw [delGraph, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
  constructor
  · rintro ⟨-, -, -, -, h⟩; exact h
  · intro h; exact ⟨trivial, hx, trivial, hy, h⟩

theorem avoid_le_del :
    (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card := by
  have hsub : C.filter (fun e => ∀ v ∈ e, v ∉ U) ⊆
      (delGraph (edgeInducedGraph G C hC) U).edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
    rcases e with ⟨a, b⟩
    have ha := (del_mem G C hC U).2 (hall a (Sym2.mem_mk_left a b))
    have hb := (del_mem G C hC U).2 (hall b (Sym2.mem_mk_right a b))
    refine Finset.mem_image.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, del_adj]
    exact heC
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- an edge of `H − U` makes its component nontrivial -/
theorem ec_pos {x y : ((⊤ : (edgeInducedGraph G C hC).Subgraph).deleteVerts (U : Set V)).verts}
    (h : (delGraph (edgeInducedGraph G C hC) U).Adj x y) :
    1 ≤ ((delGraph (edgeInducedGraph G C hC) U).induce
      ((delGraph (edgeInducedGraph G C hC) U).connectedComponentMk x).supp).edgeFinset.card := by
  have hx : x ∈ ((delGraph (edgeInducedGraph G C hC) U).connectedComponentMk x).supp := by
    simp [ConnectedComponent.mem_supp_iff]
  have hy : y ∈ ((delGraph (edgeInducedGraph G C hC) U).connectedComponentMk x).supp := by
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj h).symm
  apply Finset.card_pos.2
  exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact h⟩

theorem comp_shape (hT : compHalfSum (edgeInducedGraph G C hC) U = 3)
    (hE : 13 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card) :
    (Wset C U).card ≤ 7 ∨ ∃ A B : Finset V, A.card = 5 ∧ B.card = 3 ∧ (∀ a ∈ A, a ∉ U) ∧ (∀ b ∈ B, b ∉ U) ∧
      (∀ a ∈ A, ∀ b ∈ B, a ≠ b) ∧ (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → s(a, a') ∈ C) ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → s(b, b') ∈ C) ∧ (∀ a ∈ A, ∀ b ∈ B, s(a, b) ∉ C) ∧
      (C.filter fun e => ∀ v ∈ e, v ∉ U).card = 13 := by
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
  by_cases h3 : ∃ c0 : (DD).ConnectedComponent, c0.supp.ncard / 2 = 3
  · left
    obtain ⟨c0, hc0⟩ := h3
    have hrest := Finset.add_sum_erase Finset.univ (fun c : (DD).ConnectedComponent => c.supp.ncard / 2)
      (Finset.mem_univ c0)
    have hsub : Wset C U ⊆ cset G C hC U c0 := by
      intro v hv
      obtain ⟨hvU, w, hwU, hvw⟩ := (Finset.mem_filter.1 hv).2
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
  · by_cases h2 : ∃ c0 : (DD).ConnectedComponent, c0.supp.ncard / 2 = 2
    · right
      obtain ⟨c0, hc0⟩ := h2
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
      have hn1' : c1.supp.ncard = 3 := by
        rcases hn1 with h | h
        · rw [h] at hb1; rw [hn0'] at hb0; simp [Nat.choose] at hb0 hb1; omega
        · exact h
      rw [hn0'] at hb0; rw [hn1'] at hb1
      have c52 : Nat.choose 5 2 = 10 := by decide
      have c32 : Nat.choose 3 2 = 3 := by decide
      rw [c52] at hb0; rw [c32] at hb1
      have hfull0 : ((DD).induce c0.supp).edgeFinset.card = 10 := by omega
      have hfull1 : ((DD).induce c1.supp).edgeFinset.card = 3 := by omega
      have hcomp : ∀ c : (DD).ConnectedComponent, ((DD).induce c.supp).edgeFinset.card = c.supp.ncard.choose 2 →
          ∀ a ∈ cset G C hC U c, ∀ a' ∈ cset G C hC U c, a ≠ a' → s(a, a') ∈ C := by
        intro c hc a ha a' ha' hne
        obtain ⟨ha1, ha2⟩ := (Finset.mem_filter.1 ha).2
        obtain ⟨ha1', ha2'⟩ := (Finset.mem_filter.1 ha').2
        have hcard : Fintype.card c.supp = c.supp.ncard := by
          rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        have := complete_of_card ((DD).induce c.supp) (by rw [hcard]; exact hc) ⟨⟨a, ha1⟩, ha2⟩ ⟨⟨a', ha1'⟩, ha2'⟩
          (fun h => hne (by simpa using congrArg (fun x => x.1.1) h))
        rw [SimpleGraph.induce_adj] at this
        exact (del_adj G C hC U).1 this
      have hdisjU : ∀ c : (DD).ConnectedComponent, ∀ a ∈ cset G C hC U c, a ∉ U := by
        intro c a ha
        obtain ⟨ha1, -⟩ := (Finset.mem_filter.1 ha).2
        exact (del_mem G C hC U).1 ha1
      have hne01 : c1 ≠ c0 := (Finset.mem_erase.1 hc1m).1
      refine ⟨cset G C hC U c0, cset G C hC U c1, by rw [cset_card, hn0'], by rw [cset_card, hn1'],
        hdisjU c0, hdisjU c1, ?_, hcomp c0 (by rw [hn0', c52]; exact hfull0),
        hcomp c1 (by rw [hn1', c32]; exact hfull1), ?_, ?_⟩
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
      · omega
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
