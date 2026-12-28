import MathProofs.DyadicRank.MomentIsland
import MathProofs.DyadicRank.MomentShelterMass

/-! Deleting entire source rows can only replace a trace by the
shared blank. This comparison precedes the degree and weight tests. -/
noncomputable section
namespace DyadicRank.MomentShelter
open Finset
open MomentIsland (part)
open MomentLocal (letters mass root)
open MomentTrace (rows)
open Route (Input)
variable {n : ℕ}

theorem trace_part (N : Input n) (f : Fin n → Bool) (b : Bool)
    {s t u : Finset (Fin n)} (hu : u ∈ rows (part N f b) s t) :
    u = ∅ ∨ u ∈ rows N s t := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  by_cases he : f x = b
  · exact Or.inr (mem_image.mpr ⟨x,hx,by rw [part,ite_eq_left he]⟩)
  · left
    simp [part,he]

theorem letters_part (N : Input n) (f : Fin n → Bool) (b : Bool) (vs : List (Fin n)) :
    letters (part N f b) vs ≤ letters N vs := by
  unfold letters MomentObstruction.alphabet
  refine card_le_card ?_
  intro u hu
  rcases mem_insert.mp hu with he|he
  · exact mem_insert.mpr (Or.inl he)
  apply mem_insert.mpr
  rcases mem_union.mp he with hl|hr
  · rcases trace_part N f b hl with h|h
    · exact Or.inl h
    · exact Or.inr (mem_union_left _ h)
  · rcases trace_part N f b hr with h|h
    · exact Or.inl h
    · exact Or.inr (mem_union_right _ h)

theorem mass_part (N : Input n) (f : Fin n → Bool) (b : Bool) (d : ℕ)
    (vs : List (Fin n)) (a : ℕ) : mass (part N f b) d vs a ≤ mass N d vs a := by
  induction d generalizing vs a with
  | zero => exact le_rfl
  | succ d ih =>
    simp only [mass]
    exact max_le_max (Nat.add_le_add (ih _ _) (ih _ _))
      (Nat.mul_le_mul (Nat.pow_le_pow_left (letters_part N f b vs) _)
        (Nat.add_le_add (ih _ _) (ih _ _)))

theorem root_part (o : Order (Fin n)) (N : Input n) (f : Fin n → Bool) (b : Bool) (p : ℕ) :
    root o (part N f b) p ≤ root o N p :=
  mass_part N f b _ _ _

end DyadicRank.MomentShelter
