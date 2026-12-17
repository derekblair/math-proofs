import NonHeavyEdgeBudget

namespace StrongCliqueWeighted

open scoped BigOperators
variable {W : Type*} [DecidableEq W]

/-- An exterior edge from one endpoint forbids the opposite endpoint
from having a selected contact to any heavy partner. -/
theorem no_partner_contact_opposite_outside
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M) (Z : Finset W)
    (hZ : ∀ z ∈ Z, FreeOf M z) {a b c d x : W}
    (hab : s(a,b) ∈ M) (hcd : s(c,d) ∈ M) (hne : s(a,b) ≠ s(c,d))
    (hx : x ∈ Z) (hax : H.Adj a x) (hc : 2 ≤ (Z.filter (H.Adj c)).card) :
    ¬ H.Adj b d := by
  classical
  intro hbd
  let Y := Z.filter (H.Adj c)
  have hye : (Y.erase x).Nonempty := by
    apply Finset.card_pos.mp
    by_cases hm : x ∈ Y
    · rw [Finset.card_erase_of_mem hm]
      change 2 ≤ Y.card at hc
      omega
    · rw [Finset.erase_eq_of_notMem hm]
      change 2 ≤ Y.card at hc
      omega
  obtain ⟨y, hy⟩ := hye
  obtain ⟨hyx,hym⟩ := Finset.mem_erase.mp hy
  obtain ⟨hyZ,hcy⟩ := Finset.mem_filter.mp hym
  exact hyx ((no_five_augment H M hM hab hcd hne (hZ x hx) (hZ y hyZ)
    hax hbd hcy).symm)

theorem combined_pair_incidence_bound
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M) (O : MatchingOrientation M)
    (Z : Finset W) (hZ : ∀ z ∈ Z, FreeOf M z)
    (A : Finset {e // e ∈ M})
    (hheavy : ∀ i ∈ A, 2 ≤ (Z.filter (H.Adj (O.root i))).card)
    (cap : ℕ) (hcap : 2 ≤ cap) (i : {e // e ∈ M}) (hi : i ∉ A)
    (ha : (Z.filter (H.Adj (O.root i))).card ≤ cap)
    (hb : (Z.filter (H.Adj (O.partner i))).card ≤ cap) :
    let J := A.image O.partner
    let a := O.root i
    let b := O.partner i
    (Z.filter (H.Adj a)).card + (Z.filter (H.Adj b)).card +
      (J.filter (H.Adj a)).card + (J.filter (H.Adj b)).card ≤
      2*A.card + (cap-A.card) := by
  classical
  let J := A.image O.partner
  let a := O.root i
  let b := O.partner i
  change (Z.filter (H.Adj a)).card + (Z.filter (H.Adj b)).card +
    (J.filter (H.Adj a)).card + (J.filter (H.Adj b)).card ≤ _
  have hab : s(a,b) ∈ M := O.edge_eq i ▸ i.property
  have hba : s(b,a) ∈ M := Sym2.eq_swap ▸ hab
  have hk := light_pair_exterior_bound H M hM Z hZ hab cap hcap ha hb
  have hJC : J.card = A.card := Finset.card_image_of_injective _ (O.partner_injective hM.1)
  have hj : ∀ v, (J.filter (H.Adj v)).card ≤ A.card := by
    intro v
    rw [← hJC]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hcross : ∀ {u v x}, s(u,v) ∈ M → s(u,v) = i.val →
      x ∈ Z → H.Adj u x → (J.filter (H.Adj v)).card = 0 := by
    intro u v x huv hI hx hux
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyJ,hvy⟩ := Finset.mem_filter.mp hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hyJ
    have hne : i.val ≠ j.val := fun he ↦ hi ((Subtype.ext he : i = j).symm ▸ hj)
    exact no_partner_contact_opposite_outside H M hM Z hZ huv
      (O.edge_eq j ▸ j.property) (by rw [hI,← O.edge_eq j]; exact hne)
      hx hux (hheavy j hj) hvy
  by_cases haZ : (Z.filter (H.Adj a)).Nonempty
  · obtain ⟨x,hx⟩ := haZ
    obtain ⟨hxZ,hax⟩ := Finset.mem_filter.mp hx
    have hz := hcross hab (O.edge_eq i).symm hxZ hax
    have hJ := hj a
    omega
  by_cases hbZ : (Z.filter (H.Adj b)).Nonempty
  · obtain ⟨x,hx⟩ := hbZ
    obtain ⟨hxZ,hbx⟩ := Finset.mem_filter.mp hx
    have hz := hcross hba (Sym2.eq_swap.trans (O.edge_eq i).symm) hxZ hbx
    have hJ := hj b
    omega
  have ha0 : (Z.filter (H.Adj a)).card = 0 := by
    by_contra h
    exact haZ (Finset.card_pos.mp (by omega))
  have hb0 : (Z.filter (H.Adj b)).card = 0 := by
    by_contra h
    exact hbZ (Finset.card_pos.mp (by omega))
  have hJa := hj a
  have hJb := hj b
  omega

/-- Coupled outside-and-heavy-partner count for all light matched pairs. -/
theorem coupled_nonheavy_edge_budget [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (O : MatchingOrientation M) (cap : ℕ) (hcap : 2 ≤ cap)
    (A : Finset {e // e ∈ M})
    (hheavy : ∀ i ∈ A,
      2 ≤ (((Finset.univ : Finset W) \ matchedVertices M O).filter (H.Adj (O.root i))).card)
    (hlight : ∀ i ∉ A,
      (((Finset.univ : Finset W) \ matchedVertices M O).filter (H.Adj (O.root i))).card ≤ cap ∧
      (((Finset.univ : Finset W) \ matchedVertices M O).filter (H.Adj (O.partner i))).card ≤ cap) :
    H.edgeFinset.card ≤ (hitEdges H.edgeFinset (A.image O.root)).card +
      (2*(M.card-A.card)).choose 2 + (M.card-A.card)*(2*A.card+(cap-A.card)) := by
  classical
  let S := matchedVertices M O
  let Z := (Finset.univ : Finset W) \ S
  let I := A.image O.root
  let J := A.image O.partner
  let R := S \ I
  let L := R \ J
  let B := (Finset.univ : Finset {e // e ∈ M}) \ A
  let out := fun i : {e // e ∈ M} ↦
    (outwardEdges H Z (O.root i) ∪ outwardEdges H Z (O.partner i)) ∪
      (outwardEdges H J (O.root i) ∪ outwardEdges H J (O.partner i))
  let EX := B.biUnion out
  have hZ : ∀ z ∈ Z, FreeOf M z :=
    fun _ h ↦ free_if_not_matched O (Finset.mem_sdiff.mp h).2
  have rootS : ∀ i, O.root i ∈ S := fun i ↦
    (mem_matchedVertices_iff M O _).mpr ⟨i.val,i.property,O.root_mem i⟩
  have mateS : ∀ i, O.partner i ∈ S := fun i ↦
    (mem_matchedVertices_iff M O _).mpr ⟨i.val,i.property,O.partner_mem i⟩
  have hIS : I ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact rootS i
  have hJR : J ⊆ R := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_sdiff.mpr ⟨mateS i, ?_⟩
    intro h
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
    exact O.root_ne_any_partner hM.1 j i he
  have hIC : I.card = A.card := Finset.card_image_of_injective _ (O.root_injective hM.1)
  have hJC : J.card = A.card := Finset.card_image_of_injective _ (O.partner_injective hM.1)
  have hRC : R.card = 2*M.card-A.card := by
    change (S \ I).card = _
    rw [Finset.card_sdiff_of_subset hIS, matchedVertices_card O hM.1, hIC]
  have hBC : B.card = M.card-A.card := by
    change (Finset.univ \ A).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A)]
    simp
  have noJ : ∀ a ∈ J, ∀ b ∈ J, ¬H.Adj a b := by
    intro a ha b hb hab
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    have hne : i.val ≠ j.val := fun h ↦ hab.ne (congrArg O.partner (Subtype.ext h))
    have hOO : s(O.root i,O.partner i) ≠ s(O.root j,O.partner j) := by
      rw [← O.edge_eq i, ← O.edge_eq j]
      exact hne
    apply heavy_partners_not_selected H M hM (O.edge_eq i ▸ i.property)
      (O.edge_eq j ▸ j.property) hOO (Z.filter (H.Adj (O.root i)))
      (Z.filter (H.Adj (O.root j))) (hheavy i hi) (Nat.le_trans (by decide : 1 ≤ 2) (hheavy j hj)) _ _ hab
    · intro x hx
      exact ⟨hZ x (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
    · intro y hy
      exact ⟨hZ y (Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩
  have hLC : L.card = 2*(M.card-A.card) := by
    change (R \ J).card = _
    rw [Finset.card_sdiff_of_subset hJR,hRC,hJC]
    omega
  have hob : ∀ (F : Finset W) (a : W),
      (outwardEdges H F a).card ≤ (F.filter (H.Adj a)).card := by
    intro F a
    exact Finset.card_image_le
  have hEX : EX.card ≤ (M.card-A.card)*(2*A.card+(cap-A.card)) := by
    refine Finset.card_biUnion_le.trans ?_
    rw [← hBC]
    have hp : ∀ i ∈ B, (out i).card ≤ 2*A.card+(cap-A.card) := by
      intro i hi
      have hni := (Finset.mem_sdiff.mp hi).2
      have h := combined_pair_incidence_bound H M hM O Z hZ A hheavy cap hcap
        i hni (hlight i hni).1 (hlight i hni).2
      change (Z.filter (H.Adj (O.root i))).card + (Z.filter (H.Adj (O.partner i))).card +
        (J.filter (H.Adj (O.root i))).card + (J.filter (H.Adj (O.partner i))).card ≤
        2*A.card+(cap-A.card) at h
      have hz := Finset.card_union_le (outwardEdges H Z (O.root i)) (outwardEdges H Z (O.partner i))
      have hj := Finset.card_union_le (outwardEdges H J (O.root i)) (outwardEdges H J (O.partner i))
      have hu := Finset.card_union_le
        (outwardEdges H Z (O.root i) ∪ outwardEdges H Z (O.partner i))
        (outwardEdges H J (O.root i) ∪ outwardEdges H J (O.partner i))
      change (((outwardEdges H Z (O.root i)) ∪ (outwardEdges H Z (O.partner i))) ∪
        ((outwardEdges H J (O.root i)) ∪ (outwardEdges H J (O.partner i)))).card ≤ _
      have hza := hob Z (O.root i)
      have hzb := hob Z (O.partner i)
      have hja := hob J (O.root i)
      have hjb := hob J (O.partner i)
      omega
    simpa using (Finset.sum_le_sum (fun i hi ↦ hp i hi) :
      (∑ i ∈ B, (out i).card) ≤ ∑ _ ∈ B, (2*A.card+(cap-A.card)))
  have fromL : ∀ a ∈ L, ∀ b, b ∈ Z ∨ b ∈ J → H.Adj a b → s(a,b) ∈ EX := by
    intro a ha b hb hab
    obtain ⟨haR,haJ⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨haS,haI⟩ := Finset.mem_sdiff.mp haR
    obtain ⟨e,he,hea⟩ := (mem_matchedVertices_iff M O a).mp haS
    let i : {e // e ∈ M} := ⟨e,he⟩
    have haa : a ∈ i.val := hea
    rw [O.edge_eq i] at haa
    have hni : i ∉ A := by
      intro hi
      rcases Sym2.mem_iff.mp haa with h | h
      · exact haI (Finset.mem_image.mpr ⟨i,hi,h.symm⟩)
      · exact haJ (Finset.mem_image.mpr ⟨i,hi,h.symm⟩)
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hni⟩,?_⟩
    rcases Sym2.mem_iff.mp haa with rfl | rfl <;> rcases hb with hb | hb
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,hab⟩,rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,hab⟩,rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,hab⟩,rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,hab⟩,rfl⟩))
  have noJZ : ∀ a ∈ J, ∀ b ∈ Z, ¬ H.Adj a b := by
    intro a ha b hb hab
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have h := zero_exterior_of_heavy_mate H M hM Z hZ (O.edge_eq i ▸ i.property) (hheavy i hi)
    have hm : b ∈ Z.filter (H.Adj (O.partner i)) := Finset.mem_filter.mpr ⟨hb,hab⟩
    rw [h] at hm
    exact Finset.notMem_empty _ hm
  have hclass : ∀ a, a ∉ I → a ∈ L ∨ a ∈ Z ∨ a ∈ J := by
    intro a ha
    by_cases h : a ∈ S
    · by_cases hj : a ∈ J
      · exact Or.inr (Or.inr hj)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨h,ha⟩,hj⟩)
    · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))
  have wall : H.edgeFinset ⊆ (hitEdges H.edgeFinset I ∪ internalPairs L) ∪ EX := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro he
      have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      by_cases ha : a ∈ I
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_hitEdges.mpr ⟨he,a,ha,by simp⟩))
      by_cases hb : b ∈ I
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_hitEdges.mpr ⟨he,b,hb,by simp⟩))
      rcases hclass a ha with haL | haO <;> rcases hclass b hb with hbL | hbO
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        refine mem_internalPairs.mpr ⟨?_,ambient_no_diagonal H _ he⟩
        intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact haL
        · exact hbL
      · exact Finset.mem_union_right _ (fromL a haL b hbO hab)
      · apply Finset.mem_union_right
        rw [Sym2.eq_swap]
        exact fromL b hbL a haO hab.symm
      · rcases haO with haZ | haJ <;> rcases hbO with hbZ | hbJ
        · exact (free_not_selected H M hM (hZ _ haZ) (hZ _ hbZ) hab).elim
        · exact (noJZ _ hbJ _ haZ hab.symm).elim
        · exact (noJZ _ haJ _ hbZ hab).elim
        · exact (noJ _ haJ _ hbJ hab).elim
  have htot := Finset.card_le_card wall
  have hu := Finset.card_union_le (hitEdges H.edgeFinset I ∪ internalPairs L) EX
  have hv := Finset.card_union_le (hitEdges H.edgeFinset I) (internalPairs L)
  rw [internalPairs_card,hLC] at hv
  change H.edgeFinset.card ≤ (hitEdges H.edgeFinset I).card +
    (2*(M.card-A.card)).choose 2 + (M.card-A.card)*(2*A.card+(cap-A.card))
  omega

#print axioms combined_pair_incidence_bound
#print axioms coupled_nonheavy_edge_budget
end StrongCliqueWeighted
