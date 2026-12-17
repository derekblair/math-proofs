import MatchingOrientation
import DenseBlockPath

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- Turn a matching in a finite vertex set into the corresponding
partition. The number of blocks drops by exactly the matching size. -/
theorem matching_partition_into_blocks (B : SimpleGraph V) (S : Finset V)
    (M : Finset (Sym2 V)) (hM : EdgeMatching B M) (hIn : ∀ e ∈ M, ∀ x ∈ e, x ∈ S) :
    ∃ P : Finset (Finset V),
      P.card+M.card = S.card ∧
      (∀ U ∈ P, U ⊆ S) ∧
      (∀ U ∈ P, ∀ T ∈ P, U ≠ T → Disjoint U T) ∧
      (∀ U ∈ P, (∃ a, U = {a}) ∨ ∃ a b, B.Adj a b ∧ U = {a,b}) ∧
      (∀ a ∈ S, ∃ U ∈ P, a ∈ U) ∧
      (∀ a ∈ S, FreeOf M a → ({a} : Finset V) ∈ P) := by
  classical
  obtain ⟨O,_⟩ := MatchingOrientation.exists_prioritized M (fun _ ↦ True)
  let R := matchedVertices M O
  let X := S \ R
  let one : V → Finset V := fun a ↦ {a}
  let two : {e // e ∈ M} → Finset V := fun i ↦ {O.root i,O.partner i}
  let P₁ := X.image one
  let P₂ := (Finset.univ : Finset {e // e ∈ M}).image two
  have hRsub : R ⊆ S := by
    intro a ha
    obtain ⟨e,he,hae⟩ := (mem_matchedVertices_iff M O a).mp ha
    exact hIn e he a hae
  have hTwo (i : {e // e ∈ M}) (a : V) : a ∈ two i ↔ a ∈ i.val := by
    rw [O.edge_eq i]
    simp [two,Sym2.mem_iff]
  have hPair (i : {e // e ∈ M}) : B.Adj (O.root i) (O.partner i) := by
    have hi := hM.1 i.val i.property
    rwa [O.edge_eq i] at hi
  have hOneInj : Function.Injective one := by
    intro a b h
    have ha : a ∈ one a := by simp [one]
    rw [h] at ha
    simpa [one] using ha
  have hTwoInj : Function.Injective two := by
    intro i j h
    by_contra hne
    have hm : O.root i ∈ two i := by simp [two]
    have hm' : O.root i ∈ two j := h ▸ hm
    exact O.disjoint_indices hM hne (O.root_mem i) ((hTwo j _).mp hm') rfl
  have h₂ (U : Finset V) (hu : U ∈ P₂) (a : V) (ha : a ∈ U) : a ∈ R := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact (mem_matchedVertices_iff M O a).mpr ⟨i.val,i.property,(hTwo i a).mp ha⟩
  have h₁ (U : Finset V) (hu : U ∈ P₁) (a : V) (ha : a ∈ U) : a ∈ X := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    have he : a = z := by simpa [one] using ha
    exact he.symm ▸ hz
  have hFamDis : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro U hu hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_sdiff.mp ha).2 (h₂ (one a) hv a (by simp [one]))
  have hP₁ : P₁.card = S.card-2*M.card := by
    rw [Finset.card_image_of_injective _ hOneInj]
    exact (Finset.card_sdiff_of_subset hRsub).trans
      (congrArg (fun n ↦ S.card-n) (matchedVertices_card O hM))
  have hP₂ : P₂.card = M.card := by
    rw [Finset.card_image_of_injective _ hTwoInj]
    simp
  have hBound : 2*M.card ≤ S.card := by
    have hh := Finset.card_le_card hRsub
    simpa only [R,matchedVertices_card O hM] using hh
  have hCard : (P₁∪P₂).card+M.card = S.card := by
    rw [Finset.card_union_of_disjoint hFamDis,hP₁,hP₂]
    omega
  refine ⟨P₁∪P₂,hCard,?_,?_,?_,?_,?_⟩
  · intro U hu a ha
    rcases Finset.mem_union.mp hu with hu | hu
    · exact (Finset.mem_sdiff.mp (h₁ _ hu _ ha)).1
    · exact hRsub (h₂ _ hu _ ha)
  · intro U hu T ht hne
    rw [Finset.disjoint_left]
    intro a haU haT
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ht
      have he₁ : a = u := by simpa [one] using haU
      have he₂ : a = v := by simpa [one] using haT
      exact hne (congrArg one (he₁.symm.trans he₂))
    · exact (Finset.mem_sdiff.mp (h₁ _ hu _ haU)).2 (h₂ _ ht _ haT)
    · exact (Finset.mem_sdiff.mp (h₁ _ ht _ haT)).2 (h₂ _ hu _ haU)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
      exact O.disjoint_indices hM (fun he ↦ hne (congrArg two he))
        ((hTwo i a).mp haU) ((hTwo j a).mp haT) rfl
  · intro U hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
      exact Or.inl ⟨a,rfl⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      exact Or.inr ⟨O.root i,O.partner i,hPair i,rfl⟩
  · intro a ha
    by_cases hh : a ∈ R
    · obtain ⟨e,he,hae⟩ := (mem_matchedVertices_iff M O a).mp hh
      let i : {e // e ∈ M} := ⟨e,he⟩
      exact ⟨two i,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),
        (hTwo i a).mpr hae⟩
    · exact ⟨one a,Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨a,Finset.mem_sdiff.mpr ⟨ha,hh⟩,rfl⟩),by simp [one]⟩
  · intro a ha hf
    have hn : a ∉ R := by
      intro h
      obtain ⟨e,he,hae⟩ := (mem_matchedVertices_iff M O a).mp h
      exact hf e he hae
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_sdiff.mpr ⟨ha,hn⟩,rfl⟩)

#print axioms matching_partition_into_blocks
end StrongCliqueWeighted
