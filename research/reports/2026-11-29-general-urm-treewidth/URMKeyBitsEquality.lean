import URMKeyBitsRow

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits
open Routing
/-- Run an XOR and an OR for each common bit position, using the
end of either list as the stopping condition. -/
def different : List Bool → List Bool → Output Bool
  | [], [] => ⟨false,0⟩
  | [], _::_ => ⟨true,0⟩
  | _::_, [] => ⟨true,0⟩
  | a::xs, b::ys =>
    let t := different xs ys
    ⟨Bool.xor a b || t.value,t.gates+2⟩

theorem different_spec (xs ys : List Bool) :
    (different xs ys).value = false ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [different]
  | cons a xs ih =>
    cases ys with
    | nil => simp [different]
    | cons b ys => cases a <;> cases b <;> simp [different,ih]

theorem different_cost (xs ys : List Bool) :
    (different xs ys).gates = 2 * min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [different]
  | cons a xs ih =>
    cases ys with
    | nil => simp [different]
    | cons b ys => rw [different]; simp only [ih,List.length_cons]; omega

variable {b : ℕ}

def equalKey (x y : State b) : Output Bool :=
  let z := different (encodeKey x) (encodeKey y)
  ⟨Bool.xor z.value true,z.gates+1⟩

theorem equalKey_iff (x y : State b) : (equalKey x y).value = true ↔ x = y := by
  have flip (a : Bool) : Bool.xor a true = true ↔ a = false := by cases a <;> decide
  simp only [equalKey,flip,different_spec,(key_inj (b := b)).eq_iff]

def gateLimit (b : ℕ) := 2*keyWidth b + 1

theorem equalKey_bound (x y : State b) (h : Good x) :
    (equalKey x y).gates ≤ gateLimit b := by
  simp only [equalKey,different_cost,gateLimit]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ((min_le_left _ _).trans (key_length x h))) _

/-- Use the bit comparison in either of the generic table operations.
Their results are independent of the chosen equality instance. -/
def bitDecider (b : ℕ) : DecidableEq (State b) := fun x y =>
  if h : (equalKey x y).value = true then isTrue ((equalKey_iff x y).mp h)
  else isFalse (fun e => h ((equalKey_iff x y).mpr e))

theorem decider_eq (b : ℕ) : bitDecider b = (inferInstance : DecidableEq (State b)) :=
  Subsingleton.elim _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.different_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.different_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.equalKey_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.equalKey_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.decider_eq
