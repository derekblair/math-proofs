import URMExtentRead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Memory.Frame (marks marks_succ)

structure Pass where
  stage : HeadTape.Stage
  clock : List Bool
  cost : ℕ

/-- Empty-stack tests control the loop. The number of past marks
still indexes a typed port layout, whose construction is separate. -/
def blocks (n m : ℕ) : List Bool → List Bool → HeadTape.Stage → ℕ → Pass
  | [], past, s, p => ⟨s,past,p+1⟩
  | _::rest, past, s, p =>
    blocks n m rest (true::past) (Serial.cycle n m past.length s) (p+5)

theorem marks_length (j : ℕ) : (marks j).length = j := by simp [marks]

theorem blocks_eq (n m r j : ℕ) (s : HeadTape.Stage) (p : ℕ) :
    blocks n m (marks r) (marks j) s p =
      ⟨Serial.drive n m r j s,marks (j+r),p+5*r+1⟩ := by
  induction r generalizing j s p with
  | zero => simp [marks,blocks,Serial.drive]
  | succ r ih =>
    rw [marks_succ r,blocks,marks_length,← marks_succ j,ih,Serial.drive]
    rw [show j+1+r = j+r.succ by omega,show p+5+5*r+1 = p+5*r.succ+1 by omega]

def startBlocks (n m : ℕ) (clock t b : List Bool) :=
  blocks n m clock [] ⟨⟨[],t,0,0,0⟩,b,[],0⟩ 0

theorem startBlocks_eq (n m r : ℕ) (t b : List Bool) :
    startBlocks n m (marks r) t b = ⟨Serial.execute n m r t b,marks r,5*r+1⟩ := by
  have h := blocks_eq n m r 0 ⟨⟨[],t,0,0,0⟩,b,[],0⟩ 0
  simp only [zero_add] at h
  exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.marks_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.blocks_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.startBlocks_eq
