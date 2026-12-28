import URMStorageControlOrder

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

theorem move_earlier {x y : Node} {k : ℕ} (h : move x = some (k,y)) : earlier y x := by
  cases x with
  | halt => cases h
  | next r l s w =>
    cases e : getBit r with
    | none =>
      simp only [move,e] at h
      cases h
      left
      simp only [phaseRank]
      omega
    | some a =>
      obtain ⟨b,q⟩ := a
      have t := pop_short e
      simp only [move,e] at h
      cases h
      left
      simp only [phaseRank]
      split <;> omega
  | reading r l a s w =>
    by_cases g : s.phase = .done
    · cases e : getBit s.ordered with
      | none =>
        simp only [move,g,if_true,e] at h
        cases h
        left
        simp only [phaseRank,g,if_true]
        omega
      | some pair =>
        obtain ⟨b,q⟩ := pair
        have t := pop_short e
        cases a <;> simp only [move,g,e,if_true,Bool.false_eq_true,if_false] at h <;>
          cases h <;> right <;> simp only [phaseRank,localRank,g,if_true] <;> omega
    · simp only [move,g,if_false] at h
      cases h
      exact field_earlier r l a s w g
  | rewind r l s w =>
    cases e : getBit s.saved with
    | none =>
      simp only [move,e] at h
      cases h
      exact Or.inl (show 1 < 2 by decide)
    | some a =>
      obtain ⟨b,q⟩ := a
      have t := pop_short e
      simp only [move,e] at h
      cases h
      exact Or.inr ⟨rfl,Nat.lt_of_succ_le t.le⟩
  | output r l s w dst =>
    cases e : getBit w with
    | none =>
      simp only [move,e] at h
      cases h
      exact Or.inl (show 0 < 1 by decide)
    | some a =>
      obtain ⟨b,q⟩ := a
      have t := pop_short e
      simp only [move,e] at h
      cases h
      exact Or.inr ⟨rfl,Nat.lt_of_succ_le t.le⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.move_earlier
