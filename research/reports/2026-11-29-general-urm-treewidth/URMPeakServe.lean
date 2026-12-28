import URMPeakClock
import URMRosterSupply

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
open Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks)
open KeyBits
variable {b : ℕ}

/-- Retain a separate delivered word in addition to the loaded
heads, so a caller may keep it throughout another complete load. -/
def delivered (a d x : Head) (i : ℕ) :=
  loadCut a d x i + cells (loadRow a d x).word

def loadLimit (b : ℕ) := 7*(keyWidth b+1)+2*b+4*depth b

theorem delivered_le (u : State b) (hu : Good u) (i : ℕ) :
    delivered (timer b) (timer (depth b)) (marked u [] []) i ≤ loadLimit b := by
  let y := (rowField b u.1 u.2.1).bits u.2.2
  have word := (loadRow_eq u hu _ _ (Roster.timerSize b) (Roster.timerSize (depth b)) [] []).1
  have bound := loadCut_le (timer b) (timer (depth b)) u.1 u.2.1 (List.ofFn y ++ []) [] i
  have w := row_span b u.1 u.2.1
  simp only [CodeGen.field_eq hu.2.1 hu.2.2.1] at w
  have k := frame_length hu.2.1 hu.2.2.1
  rw [delivered,word,marked_eq]
  simp only [loadLimit,cells,timer,marks,Emit.payload,headBits,List.length_replicate,
    List.length_append,tag_length,List.length_ofFn,List.length_nil,y] at bound ⊢
  omega

def singleCells (a : Head) (i : ℕ) (k : List Bool) :=
  let d := Roster.dimensions a
  delivered d.slots d.digit (Feeder.stamp k) i

/-- Keep two independent cuts together, along with both results and
the compatibility bit. Enter the loads on the returned source heads. -/
def pairCells (a : Head) (i j : ℕ) (k l : List Bool) :=
  let d := Roster.dimensions a
  let z := Feed.inspect d.slots (Feeder.stamp k) (Feeder.stamp l)
  delivered z.width d.digit z.left i + delivered z.width d.digit z.right j + 1

variable (a : Head) (ha : a.live.length = b)
include ha in
theorem singleCells_le (i : ℕ) (u : State b) (hu : Good u) :
    singleCells a i (encodeKey u) ≤ loadLimit b := by
  simp only [singleCells,Roster.dimensions_eq a b ha,Feeder.stamp_eq]
  exact delivered_le u hu i

include ha in
theorem pairCells_le (i j : ℕ) (u v : State b) (hu : Good u) (hv : Good v) :
    pairCells a i j (encodeKey u) (encodeKey v) ≤ 2*loadLimit b+1 := by
  obtain ⟨width,left,right⟩ := inspect_exact u v _ (Roster.timerSize b) [] [] [] []
  simp only [pairCells,Roster.dimensions_eq a b ha,Feeder.stamp_eq,width,left,right,two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add (delivered_le u hu i) (delivered_le v hv j)) _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.delivered_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.singleCells_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.pairCells_le
