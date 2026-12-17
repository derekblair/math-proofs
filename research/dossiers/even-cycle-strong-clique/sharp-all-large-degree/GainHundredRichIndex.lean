import MatchingOrientation

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W]

/-- Extend the oriented matching's root-to-partner map to all vertices. -/
theorem MatchingOrientation.exists_mate_map {J : SimpleGraph W} {M : Finset (Sym2 W)}
    (O : MatchingOrientation M) (hM : EdgeMatching J M) (fallback : W) :
    ∃ mate : W → W, ∀ i, mate (O.root i) = O.partner i := by
  classical
  have h (x : W) : ∃ y : W, ∀ i, O.root i = x → y = O.partner i := by
    by_cases hx : ∃ i, O.root i = x
    · obtain ⟨j,hj⟩ := hx
      exact ⟨O.partner j,fun i hi ↦ congrArg O.partner (O.root_injective hM (hj.trans hi.symm))⟩
    · exact ⟨fallback,fun i hi ↦ (hx ⟨i,hi⟩).elim⟩
  choose mate hm using h
  exact ⟨mate,fun i ↦ hm (O.root i) i rfl⟩

/-- Counting contacts indexed by heavy roots gives precisely the number
of adjacent heavy mates; no loss from collisions is needed. -/
theorem MatchingOrientation.mate_filter_card {J : SimpleGraph W} {M : Finset (Sym2 W)}
    (O : MatchingOrientation M) (hM : EdgeMatching J M) (A : Finset {e // e ∈ M})
    (mate : W → W) (hm : ∀ i, mate (O.root i) = O.partner i)
    (P : W → Prop) [DecidablePred P] :
    ((A.image O.root).filter fun x ↦ P (mate x)).card =
      ((A.image O.partner).filter P).card := by
  classical
  let B := A.filter fun i ↦ P (O.partner i)
  have hr : B.image O.root = (A.image O.root).filter (fun x ↦ P (mate x)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hi,hP⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,hi,rfl⟩,by simpa only [hm] using hP⟩
    · intro hx
      obtain ⟨hI,hP⟩ := Finset.mem_filter.mp hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hI
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,by simpa only [hm] using hP⟩,rfl⟩
  have hp : B.image O.partner = (A.image O.partner).filter P := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hi,hP⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,hi,rfl⟩,hP⟩
    · intro hx
      obtain ⟨hI,hP⟩ := Finset.mem_filter.mp hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hI
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hP⟩,rfl⟩
  rw [← hr,← hp,Finset.card_image_of_injective _ (O.root_injective hM),
    Finset.card_image_of_injective _ (O.partner_injective hM)]

/-- One rich endpoint per rich light pair. Distinct pairs have distinct
chosen ports, even if both endpoints of a pair are rich. -/
theorem MatchingOrientation.rich_port_set {J : SimpleGraph W} {M : Finset (Sym2 W)}
    (O : MatchingOrientation M) (hM : EdgeMatching J M) (B : Finset {e // e ∈ M})
    (P : W → Prop) [DecidablePred P] :
    ∃ ports : Finset W, ports ⊆ B.image O.root ∪ B.image O.partner ∧
      (∀ p ∈ ports, P p) ∧
      ports.card = (B.filter fun i ↦ P (O.root i) ∨ P (O.partner i)).card := by
  let C := B.filter fun i ↦ P (O.root i) ∨ P (O.partner i)
  let port := fun i ↦ if P (O.root i) then O.root i else O.partner i
  have memEdge (i : {e // e ∈ M}) : port i ∈ i.val := by
    dsimp [port]
    split
    · exact O.root_mem i
    · exact O.partner_mem i
  have hinj : Function.Injective port := by
    intro i j he
    by_contra hij
    exact O.disjoint_indices hM hij (memEdge i) (memEdge j) he
  refine ⟨C.image port,?_,?_,Finset.card_image_of_injective C hinj⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have hb := (Finset.mem_filter.mp hi).1
    dsimp [port]
    split
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,hb,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hb,rfl⟩)
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have hP := (Finset.mem_filter.mp hi).2
    dsimp [port]
    split
    · assumption
    · exact hP.resolve_left (by assumption)

#print axioms MatchingOrientation.exists_mate_map
#print axioms MatchingOrientation.mate_filter_card
#print axioms MatchingOrientation.rich_port_set
end StrongCliqueWeighted
