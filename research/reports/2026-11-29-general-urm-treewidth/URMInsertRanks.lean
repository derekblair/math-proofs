import URMSurvivors

namespace URMForestLift.Reduction.Summary.Bits
open Finset
variable {b n m : ℕ}

namespace Introduce
variable (s : Row b n m) (x : Fin b) (c : ↥(cells s))

theorem active_values (hx : s.1 x = false) :
    univ.image (value s x c ∘ token (activate s x c).1) =
      oldValues s c ∪ {newValue s c} := by
  rw [exposed]
  have here : (activate s x c).1 x = true := by simp [activate]
  have old (i : Fin b) (hi : s.1 i = true) :
      (activate s x c).1 i = true := by simp [activate,hi]
  ext v
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    cases i with
    | inl i =>
      by_cases e : i.val = x
      · exact mem_image.mpr ⟨.inr none,mem_univ _,by simp [token,value,e]⟩
      · have hi : s.1 i.val = true := by simpa [activate,e] using i.property
        exact mem_image.mpr ⟨.inl ⟨i.val,hi⟩,mem_univ _,by simp [token,value,e,hi]⟩
    | inr i => exact mem_image.mpr ⟨.inr (some i),mem_univ _,rfl⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    cases i with
    | inl i =>
      exact mem_image.mpr ⟨.inl ⟨i.val,old i.val i.property⟩,mem_univ _,
        old_pin s x c hx (.inl i)⟩
    | inr e =>
      cases e with
      | none => exact mem_image.mpr ⟨.inl ⟨x,here⟩,mem_univ _,by simp [value,token]⟩
      | some i => exact mem_image.mpr ⟨.inr i,mem_univ _,rfl⟩

theorem active_count (hx : s.1 x = false) :
    pinCount (canonical (activate s x c)) = (oldValues s c ∪ {newValue s c}).card :=
  (canonical_count _).trans ((indexed_count (value s x c) (token (activate s x c).1)).trans
    (congrArg Finset.card (active_values s x c hx)))

end Introduce

theorem Program.initial_count (b : ℕ) :
    pinCount (canonical (Program.initial b)) = 0 := by
  rw [canonical_count,← liveRanks_card]
  have empty : liveRanks (Program.initial b) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i,_,_⟩ := mem_image.mp hx
    cases i with
    | inl i => exact Bool.false_ne_true i.property
    | inr e => exact Fin.elim0 e
  rw [empty,card_empty]

end URMForestLift.Reduction.Summary.Bits
#print axioms URMForestLift.Reduction.Summary.Bits.Introduce.active_values
#print axioms URMForestLift.Reduction.Summary.Bits.Introduce.active_count
#print axioms URMForestLift.Reduction.Summary.Bits.Program.initial_count
