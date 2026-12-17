import MatchingOrientation

namespace StrongCliqueWeighted

open scoped BigOperators
variable {W : Type*} [DecidableEq W]

def outwardEdges (H : SimpleGraph W) [DecidableRel H.Adj] (Z : Finset W) (x : W) :
    Finset (Sym2 W) := (Z.filter (H.Adj x)).image (fun z ↦ s(x,z))

/-- Count all selected edges avoiding the heavy roots by two disjoint
sources: eligible internal pairs, and free-neighbor edges from light
matched pairs. No cycle or degree input is needed for this counting step. -/
theorem nonheavy_edge_budget [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M) (O : MatchingOrientation M)
    (cap : ℕ) (hcap : 2 ≤ cap)
    (A : Finset {e // e ∈ M})
    (hheavy : ∀ i ∈ A,
      2 ≤ (((Finset.univ : Finset W) \ matchedVertices M O).filter (H.Adj (O.root i))).card)
    (hlight : ∀ i ∉ A,
      (((Finset.univ : Finset W) \ matchedVertices M O).filter (H.Adj (O.root i))).card ≤ cap ∧
      (((Finset.univ : Finset W) \ matchedVertices M O).filter (H.Adj (O.partner i))).card ≤ cap) :
    H.edgeFinset.card ≤ (hitEdges H.edgeFinset (A.image O.root)).card +
      ((2*M.card-A.card).choose 2 - A.card.choose 2) + (M.card-A.card)*cap := by
  classical
  let S := matchedVertices M O
  let Z := (Finset.univ : Finset W) \ S
  let I := A.image O.root
  let J := A.image O.partner
  let R := S \ I
  let B := (Finset.univ : Finset {e // e ∈ M}) \ A
  let out := fun i : {e // e ∈ M} ↦ outwardEdges H Z (O.root i) ∪ outwardEdges H Z (O.partner i)
  let EX := B.biUnion out
  let INS := internalPairs R \ internalPairs J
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
  have hINS : INS.card = (2*M.card-A.card).choose 2 - A.card.choose 2 := by
    have hsub : internalPairs J ⊆ internalPairs R := by
      intro e he
      obtain ⟨hends,hnd⟩ := mem_internalPairs.mp he
      exact mem_internalPairs.mpr ⟨fun a ha ↦ hJR (hends a ha),hnd⟩
    change (internalPairs R \ internalPairs J).card = _
    rw [Finset.card_sdiff_of_subset hsub,internalPairs_card,internalPairs_card,hRC,hJC]
  have hEX : EX.card ≤ (M.card-A.card)*cap := by
    refine Finset.card_biUnion_le.trans ?_
    rw [← hBC]
    have hper : ∀ i ∈ B, (out i).card ≤ cap := by
      intro i hi
      have hn := (Finset.mem_sdiff.mp hi).2
      have hO := O.edge_eq i ▸ i.property
      have hp := light_pair_exterior_bound H M hM Z hZ hO cap hcap (hlight i hn).1 (hlight i hn).2
      have h₁ : (outwardEdges H Z (O.root i)).card ≤ (Z.filter (H.Adj (O.root i))).card :=
        Finset.card_image_le
      have h₂ : (outwardEdges H Z (O.partner i)).card ≤ (Z.filter (H.Adj (O.partner i))).card :=
        Finset.card_image_le
      have hU := Finset.card_union_add_card_inter (outwardEdges H Z (O.root i))
        (outwardEdges H Z (O.partner i))
      change (outwardEdges H Z (O.root i) ∪ outwardEdges H Z (O.partner i)).card ≤ cap
      omega
    simpa using (Finset.sum_le_sum (fun i hi ↦ hper i hi) :
        (∑ i ∈ B, (out i).card) ≤ ∑ _ ∈ B, cap)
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
  have fromS : ∀ a ∈ S, a ∉ I → ∀ b ∈ Z, H.Adj a b → s(a,b) ∈ EX := by
    intro a ha haI b hb hab
    obtain ⟨e,he,hea⟩ := (mem_matchedVertices_iff M O a).mp ha
    let i : {e // e ∈ M} := ⟨e,he⟩
    have haa : a ∈ i.val := hea
    rw [O.edge_eq i] at haa
    rcases Sym2.mem_iff.mp haa with rfl | rfl
    · have hi : i ∉ A := fun h ↦ haI (Finset.mem_image.mpr ⟨i,h,rfl⟩)
      apply Finset.mem_biUnion.mpr
      exact ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,hab⟩,rfl⟩)⟩
    · have hi : i ∉ A := by
        intro h
        have hz := zero_exterior_of_heavy_mate H M hM Z hZ (O.edge_eq i ▸ i.property) (hheavy i h)
        have hm : b ∈ Z.filter (H.Adj (O.partner i)) := Finset.mem_filter.mpr ⟨hb,hab⟩
        rw [hz] at hm
        exact Finset.notMem_empty _ hm
      apply Finset.mem_biUnion.mpr
      exact ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,hab⟩,rfl⟩)⟩
  have wall : H.edgeFinset ⊆ (hitEdges H.edgeFinset I ∪ INS) ∪ EX := by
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
      by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        apply Finset.mem_sdiff.mpr
        constructor
        · refine mem_internalPairs.mpr ⟨?_,ambient_no_diagonal H _ he⟩
          intro x hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨haS,ha⟩
          · exact Finset.mem_sdiff.mpr ⟨hbS,hb⟩
        · intro hh
          have hends := (mem_internalPairs.mp hh).1
          exact noJ a (hends a (by simp)) b (hends b (by simp)) hab
      · exact Finset.mem_union_right _ (fromS a haS ha b
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hbS⟩) hab)
      · apply Finset.mem_union_right
        rw [Sym2.eq_swap]
        exact fromS b hbS hb a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,haS⟩) hab.symm
      · exact (free_not_selected H M hM (free_if_not_matched O haS)
          (free_if_not_matched O hbS) hab).elim
  have hle := Finset.card_le_card wall
  have hU := Finset.card_union_add_card_inter (hitEdges H.edgeFinset I ∪ INS) EX
  have hU' := Finset.card_union_add_card_inter (hitEdges H.edgeFinset I) INS
  change H.edgeFinset.card ≤ (hitEdges H.edgeFinset I).card +
      ((2*M.card-A.card).choose 2 - A.card.choose 2) + (M.card-A.card)*cap
  omega

#print axioms nonheavy_edge_budget

end StrongCliqueWeighted
