import MathProofs.DyadicRank.FormulaSum

/-! Give distinct literals and binary expressions separate cells.
Input leaves address the read-only file directly. Cell zero is
reserved for a final copy, even if the root itself is an input. -/
noncomputable section
namespace DyadicRank.StoredDag
open Finset Tape
open Tape.Formula (File slot)
open scoped Classical
variable {I : Type}

def keys : Formula I → Finset (Formula I)
  | .leaf _ => ∅
  | .lit z => {.lit z}
  | .node m a b => insert (.node m a b) (keys a ∪ keys b)

abbrev Space (U : Finset (Formula I)) := File I U.card

def number (U : Finset (Formula I)) : ↥U ≃ Fin U.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe U)

def cell (U : Finset (Formula I)) (t : Formula I) : Space U :=
  if h : t ∈ U then .inr (number U ⟨t,h⟩).succ else slot I U.card 0

def source (U : Finset (Formula I)) : Formula I → Space U
  | .leaf i => .inl i
  | .lit z => cell U (.lit z)
  | .node m a b => cell U (.node m a b)

theorem distinct {U : Finset (Formula I)} {a b : Formula I}
    (ha : a ∈ U) (hb : b ∈ U) (he : cell U a = cell U b) : a = b := by
  rw [cell,cell,dite_eq_left ha,dite_eq_left hb] at he
  have h : number U ⟨a,ha⟩ = number U ⟨b,hb⟩ := by
    apply Fin.ext
    exact Nat.succ.inj (congrArg Fin.val (Sum.inr.inj he))
  exact congrArg Subtype.val ((number U).injective h)

theorem input_ne (U : Finset (Formula I)) (t : Formula I) (i : I) :
    (Sum.inl i : Space U) ≠ cell U t := by
  unfold cell
  split <;> simp [slot]

theorem cell_ne {U : Finset (Formula I)} {a : Formula I} (ha : a ∈ U) :
    cell U a ≠ slot I U.card 0 := by
  rw [cell,dite_eq_left ha]
  intro e
  have h := congrArg Fin.val (Sum.inr.inj e)
  change (number U ⟨a,ha⟩).val + 1 = 0 % (U.card+1) at h
  simp at h

theorem source_ne (a : Formula I) : source (keys a) a ≠ slot I (keys a).card 0 := by
  cases a with
  | leaf i => simp [source,slot]
  | lit z => exact cell_ne (by simp [keys])
  | node m a b => exact cell_ne (by simp [keys])

end DyadicRank.StoredDag
