import URMCodeLayout
import URMForestMatrix

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
variable {d p k : ℕ}

/-- The enable travels with the register. A blank passes carry unchanged.
Every cell runs the adder even when the result will be cleared. -/
abbrev Register (d : ℕ) := Bool × Bus d
abbrev Strip (d : ℕ) := List (Register d)
abbrev Phase (d : ℕ) := Bool × Strip d

def wheel (top : Bus d) (x : Register d) (carry : Bool) : Output (Bool × Register d) :=
  let eq := equalWord x.2 top
  let inc := x.1 && carry
  let clear := inc && eq.value
  let out := clear || (carry && Bool.xor x.1 true)
  let sum := ripple d x.2 (zero d) inc
  let z := selectBus d clear (digits d 0) sum.value.1
  ⟨(out,x.1,z.value),eq.gates + 5 + sum.gates + z.gates⟩

theorem wheel_gates (top : Bus d) (x : Register d) (carry : Bool) :
    (wheel top x carry).gates = 10*d+6 := by
  simp only [wheel,equalWord_gates,ripple_gates,selectBus]
  omega

theorem wheel_hold (top : Bus d) (x : Register d) :
    (wheel top x false).value = (false,x) := by
  obtain ⟨enabledBit,z⟩ := x
  cases enabledBit <;> simp [wheel,selectBus_spec,rankCount_miss]

theorem wheel_skip (top z : Bus d) :
    (wheel top (false,z) true).value = (true,false,z) := by
  simp [wheel,selectBus_spec,rankCount_miss]

theorem wheel_wrap (top : Bus d) :
    (wheel top (true,top) true).value = (true,true,digits d 0) := by
  have eq := (equalWord_spec top top).mpr rfl
  simp [wheel,eq,selectBus_spec]

theorem wheel_tick (lt : k < p) (fit : p < 2^d) :
    (wheel (digits d p) (true,digits d k) true).value =
      (false,true,digits d (k+1)) := by
  have miss : (equalWord (digits d k) (digits d p)).value = false := by
    cases h : (equalWord (digits d k) (digits d p)).value with
    | false => rfl
    | true =>
      have eq := congrArg (number d) ((equalWord_spec _ _).mp h)
      rw [number_digits _ _ (lt.trans fit),number_digits _ _ fit] at eq
      exact (lt.ne eq).elim
  have step : (ripple d (digits d k) (zero d) true).value.1 = digits d (k+1) :=
    Linker.tick_value (by omega : k+1 < 2^d)
  simp [wheel,miss,selectBus_spec,step]

/-- The carry returned by a suffix controls the next register on the left. -/
def extendPhase (top : Bus d) (x : Register d) (s : Phase d) : Phase d :=
  let y := (wheel top x s.1).value
  (y.1,y.2 :: s.2)

theorem extend_hold (top : Bus d) (x : Register d) (xs : Strip d) :
    extendPhase top x (false,xs) = (false,x::xs) := by
  simp only [extendPhase,wheel_hold]

def roll (top : Bus d) : Strip d → Output (Phase d)
  | [] => ⟨(true,[]),0⟩
  | x::xs =>
    let t := roll top xs
    let w := wheel top x t.value.1
    ⟨(w.value.1,w.value.2 :: t.value.2),t.gates + w.gates⟩

theorem roll_gates (top : Bus d) (xs : Strip d) :
    (roll top xs).gates = xs.length*(10*d+6) := by
  induction xs with
  | nil => simp [roll]
  | cons x xs ih => simp only [roll,ih,wheel_gates,List.length_cons,Nat.succ_mul]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.wheel_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.wheel_hold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.wheel_skip
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.wheel_wrap
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.wheel_tick
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.extend_hold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.roll_gates
