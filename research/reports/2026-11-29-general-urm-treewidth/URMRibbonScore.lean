import URMRibbonMeasure

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Memory.Frame (marks marks_succ rev_marks reduceWord reduceWord_spec digitsNeeded)
open KeyBits (tag)

def seedWork (m : ℕ) := 0+7*m+1+3+7*m+1+5*m+1

theorem score_pos (B m : ℕ) :
    scoreMarks (marks B) (marks (m+1)) =
      let z := reduceWord (marks (m+1)) (tag (m+1) []) (marks B) (seedWork (m+1))
      Memory.Frame.Pair.mk z.1 (marks (m+1)) z.2 := by
  have h := Extent.spread_zero (m+1) (0+7*(m+1)+1+3)
  rw [marks_succ m] at h
  simp only [scoreMarks,Extent.spread_zero]
  rw [marks_succ m]
  simp only [h]
  simp only [← marks_succ m,HeadTape.restore_eq,rev_marks,terminated,
    Extent.marks_length,seedWork]

theorem score_eq (B m : ℕ) :
    scoreMarks (marks B) (marks m) =
      ⟨marks (Nat.log 2 m+1+B),marks m,scoreWork B m⟩ := by
  cases m with
  | zero =>
    simp only [scoreWork,score_zero,show Nat.log 2 0 = 0 by simp,zero_add,add_comm 1 B]
  | succ m =>
    have h := (reduceWord_spec (m+1) (m+1) B (seedWork (m+1)) le_rfl).1
    rw [digitsNeeded,if_neg (Nat.succ_ne_zero m),add_comm B] at h
    simp only [scoreWork,score_pos,h]

theorem score_le (B m : ℕ) :
    scoreWork B m ≤ 5*(m*m)+35*m+10 := by
  cases m with
  | zero => simp [scoreWork,score_zero]
  | succ m =>
    have h := (reduceWord_spec (m+1) (m+1) B (seedWork (m+1)) le_rfl).2
    simp only [scoreWork,score_pos]
    apply h.trans
    unfold seedWork
    apply le_of_eq
    ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.score_pos
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.score_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.score_le
