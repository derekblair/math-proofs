import URMRibbonZero

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open Memory.Frame (marks marks_succ)

def disabled (u : Sizes) :=
  let z := cancel (true::true::u.exponent) u.cell [] 0
  fill z.second.tail (true::fill z.first [])

theorem disabled_eq (n m : ℕ) :
    disabled (sizes n m) = record (cellLayout n m) ⟨false,loadValue n (0,0)⟩ := by
  have h := cancel_eq (n+1+1) (width m) 0 0
  rw [show width m+(n+1+1) = cellBits n m by unfold cellBits; omega,zero_add] at h
  change cancel _ _ [] 0 = _ at h
  rw [disabled_bits]
  simp only [disabled,sizes,← marks_succ,h]
  rw [marks_succ (n+1),List.tail_cons,fill_eq,fill_eq]

def reject (n m g : ℕ) (t : List Bool) (u : Sizes) : Result n m :=
  let bits := duplicate (disabled u)
  let y := fetch (cellLayout n m) bits.kept
  ⟨⟨y.value,g⟩,bits.made,t,g,y.reads⟩

theorem reject_eq (n m g : ℕ) (t : List Bool) :
    reject n m g t (sizes n m) =
      let y : Cell n m := ⟨false,loadValue n (0,0)⟩
      let w := emit [] (record (cellLayout n m) y)
      Result.mk ⟨y,g⟩ w.1 t g w.2 := by
  have a := fetch_record (cellLayout n m) ⟨false,loadValue n (0,0)⟩ []
  rw [List.append_nil] at a
  simp only [reject,disabled_eq,duplicate_eq,a,emit_spec,List.append_nil,record_length]

/-- Includes the two start marks, timer cancellation, one
discarded mark, both fills, the bias bit, duplication and delivery. -/
def rejectWork (n m : ℕ) :=
  4+(7*(n+2)+1)+2+(5*width m+1)+2+(5*(n+1)+1)+forkFee (cellBits n m)+2*cellBits n m

theorem reject_le (n m : ℕ) : rejectWork n m ≤ 36*cellBits n m := by
  have a := cell_ge n m
  unfold rejectWork forkFee
  have b : width m = m*m+2*m+1 := by unfold width; ring
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.disabled_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.reject_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.reject_le
