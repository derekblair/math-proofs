import URMStateKey

namespace URMForestLift.Reduction.Summary

/-- Finite truth tables for one numbered summary. -/
structure Bits (B A E : Type) where
  active : B → Bool
  covered : B → Bool
  incidence : E → B ⊕ A → Bool
  selected : E → Bool
  le : B ⊕ E → B ⊕ E → Bool

namespace Bits
variable {B A E : Type}

def read (s : Bits B A E) : Summary B A E :=
  ⟨fun x => s.active x, fun x => s.covered x, fun i x => s.incidence i x,
   fun i => s.selected i, fun i j => s.le i j⟩

abbrev agrees (s t : Bits B A E) (f : Equiv.Perm A) (g : Equiv.Perm E) :=
  (∀ x, s.active x = t.active x) ∧ (∀ x, s.covered x = t.covered x) ∧
  (∀ i (x : B ⊕ A), s.incidence (g i) (x.map id f) = t.incidence i x) ∧
  (∀ i, s.selected (g i) = t.selected i) ∧
  (∀ i j : B ⊕ E, s.le (i.map id g) (j.map id g) = t.le i j)

theorem agrees_iff (s t : Bits B A E) (f : Equiv.Perm A) (g : Equiv.Perm E) :
    agrees s t f g ↔ s.read.pull f g = t.read := by
  simp only [Summary.ext_iff, pull, read, funext_iff, agrees]
  simp only [eq_iff_iff, ← Bool.eq_iff_iff]

variable {b n m : ℕ}
abbrev Numbered (b n m : ℕ) := Bits (Fin b) (Fin n) (Fin m)

def sameKey (s t : Numbered b n m) : Bool :=
  decide (∃ (f : Equiv.Perm (Fin n)) (g : Equiv.Perm (Fin m)), agrees s t f g)

theorem sameKey_iff (s t : Numbered b n m) :
    sameKey s t = true ↔
    s.read.key (Equiv.refl _) (Equiv.refl _) = t.read.key (Equiv.refl _) (Equiv.refl _) := by
  simp only [sameKey, decide_eq_true_eq, key_eq, agrees_iff]

theorem candidates :
    Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) =
      Nat.factorial n * Nat.factorial m := by
  simp [Fintype.card_perm]

end Bits
end URMForestLift.Reduction.Summary
#print axioms URMForestLift.Reduction.Summary.Bits.agrees_iff
#print axioms URMForestLift.Reduction.Summary.Bits.sameKey_iff
#print axioms URMForestLift.Reduction.Summary.Bits.candidates
