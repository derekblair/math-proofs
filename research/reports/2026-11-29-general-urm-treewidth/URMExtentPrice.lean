import URMExtentThread

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Routing Dense Linker
variable {m : ℕ} {α : Type}

/-- Both directions have m probes in the successful branch.
Include the decision tape split, its pops and its end test. -/
def increment (n g : ℕ) (x : Streams m) :=
  if (HeadTape.screen g x.input false).1 then 0
  else cost n m x.steps+(m+1)*(5*x.steps+1)+(10*m+2)

/-- At the start of either walk the running charge contains the
edge split, recovery and first block loop. The final supply in
runDown_eq and runUp_eq has exactly this combined increment. -/
theorem paid_eq (n m r : ℕ) :
    (0+7*m+1)+cost n m r+(5*r+1)+m*(5*r+1+3)+1 =
      cost n m r+(m+1)*(5*r+1)+(10*m+2) := by ring

theorem spent (n m r : ℕ) :
    cost n m r+(m+1)*(5*r+1)+(10*m+2) ≤
      39*(tapeBits n m r+HeadTape.control r m)+3 := by
  have c := cost_le n m r
  have h := Nat.mul_le_mul_left (m+1) (show 5*r+1+10 ≤ 39*(r+2) by omega)
  rw [mul_left_comm (m+1) 39,mul_add (m+1) (5*r+1) 10] at h
  unfold HeadTape.control
  omega

theorem invoice_room (x : Allocation.Run m) (n g : ℕ) (s : Streams m) (k : Bus (m+1))
    (marker move : ℕ) (select : Maps m → Measured α)
    (same : s = x.result.value.program.value)
    (ok : (HeadTape.screen g s.input false).1 = false) :
    s.tape.length+HeadTape.control s.steps m ≤ invoice x n g s k marker move select := by
  have paid : s.tape.length = x.result.value.program.value.tape.length := by rw [same]
  simp only [invoice,Pulse.sessionBill,Pulse.session_eq,ok,Bool.false_eq_true,if_false,
    HeadTape.surcharge,HeadTape.charge,Allocation.cost,Producer.walkBill,Linker.bill]
  omega

theorem increment_le (x : Allocation.Run m) (n g : ℕ) (s : Streams m) (k : Bus (m+1))
    (marker move : ℕ) (select : Maps m → Measured α)
    (same : s = x.result.value.program.value) (len : s.tape.length = tapeBits n m s.steps) :
    increment n g s ≤ 39*invoice x n g s k marker move select+3 := by
  cases h : (HeadTape.screen g s.input false).1 with
  | true => simp [increment,h]
  | false =>
    have a := invoice_room x n g s k marker move select same h
    rw [len] at a
    simp only [increment,h,Bool.false_eq_true,if_false]
    exact (spent n m s.steps).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ a) _)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.paid_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.spent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.invoice_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.increment_le
