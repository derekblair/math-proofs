import URMRawSelect

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

/-- The actual six-head charge for the consecutive record fields.
The selector pop, latch and rewind are outside this sum. -/
def fieldWork : List Bool → List Bool → Cursor → ℕ
  | [], _, _ => 0
  | _::bs, u, h =>
    let x := Spindle.run (Spindle.initial u h)
    let z := Spindle.observe x.1
    x.2 + fieldWork bs z.timer z.head

theorem fieldWork_le (bs : List Bool) (d : ℕ) (h : Cursor) :
    fieldWork bs (marks d) h ≤ bs.length*(17*d+2) := by
  induction bs generalizing h with
  | nil => simp [fieldWork]
  | cons b bs ih =>
    have fee := Spindle.cost_le (marks d) h
    rw [Extent.marks_length] at fee
    have val := (Spindle.read_trace (marks d) h).2.2
    rw [field_eq] at val
    rw [fieldWork,List.length_cons,Nat.succ_mul]
    simp only [val]
    exact (Nat.add_le_add fee (ih (draw d h).2)).trans (le_of_eq (Nat.add_comm _ _))

theorem gather_paid (k d : ℕ) (a : Bus k) (h : Cursor) (prev : Option (List Bool)) :
    fieldWork (List.ofFn a) (marks d) h ≤
      17*(gather (List.ofFn a) (marks d) h prev 0).reads+2*k := by
  have e := (gather_spec k d a h prev 0).2.2
  rw [zero_add] at e
  apply (fieldWork_le (List.ofFn a) d h).trans
  rw [List.length_ofFn,e]
  exact le_of_eq (by ring)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.fieldWork_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.gather_paid
