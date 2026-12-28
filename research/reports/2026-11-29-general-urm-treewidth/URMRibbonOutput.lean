import URMRibbonIssue

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open HeadTape (restore)

def turn : List Bool → List Bool → ℕ → List Bool × ℕ
  | [], s, r => (s,r)
  | x::xs, s, r => turn xs (x::s) (r+1)

theorem turn_eq (xs s : List Bool) (r : ℕ) :
    turn xs s r = (xs.reverse ++ s,r+xs.length) := by
  induction xs generalizing s r with
  | nil => rfl
  | cons x xs ih =>
    simp only [turn,ih,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons]
    rw [show r+1+xs.length = r+(xs.length+1) by omega]

/-- Turn the ordered output of a cell port around twice, placing
the first bit at the top of the register file. The second pass
stops when its source runs out, even above a nonempty file. -/
def pushBits (s xs : List Bool) : List Bool × ℕ :=
  let a := turn xs [] 0
  ((restore a.1 s 0).1,a.2)

theorem push_eq (s xs : List Bool) : pushBits s xs = emit s xs := by
  simp only [pushBits,turn_eq,HeadTape.restore_eq,List.append_nil,List.reverse_reverse,
    zero_add,emit_spec]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.push_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.turn_eq
