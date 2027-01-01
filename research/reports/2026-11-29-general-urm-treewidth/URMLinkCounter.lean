import URMSelectorCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
open Assembly Selector

/-- Equality as words is needed to feed the previous selector decoder. -/
theorem number_injective (h : ℕ) : Function.Injective (number h) := by
  induction h with
  | zero =>
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ h ih =>
    intro x y eq
    simp only [number] at eq
    have bound (a : Bool) : bit a ≤ 1 := by cases a <;> decide
    have same : bit (x 0) = bit (y 0) := by
      have hx := bound (x 0)
      have hy := bound (y 0)
      omega
    have inj : Function.Injective bit := by
      intro a b
      cases a <;> cases b <;> decide
    have hi : (fun i : Fin h => x i.succ) = (fun i => y i.succ) := by
      apply ih
      omega
    funext i
    exact Fin.cases (motive := fun i => x i = y i) (inj same) (fun j => congrFun hi j) i

/-- The final clock also fits. Merely fitting the last register
number would not suffice when the instruction count is a power of two. -/
theorem strict_capacity (D b : ℕ) : D*3*2^attemptBits b < 2^addrWidth D b := by
  rw [addrWidth,pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (D*3))
    (by positivity)

variable {h k i : ℕ}

def tick (x : Bus h) : Output (Bus h) :=
  let z := ripple h x (zero h) true
  ⟨z.value.1,z.gates⟩

theorem tick_gates (x : Bus h) : (tick x).gates = 5*h :=
  ripple_gates h x (zero h) true

theorem tick_value (fit : k+1 < 2^h) :
    (tick (digits h k)).value = digits h (k+1) := by
  have eq := ripple_spec h (digits h k) (zero h) true
  rw [number_digits h k (by omega),number_zero,show bit true = 1 from rfl] at eq
  apply number_injective h
  rw [number_digits _ _ fit]
  change number h (ripple h (digits h k) (zero h) true).value.1 = _
  cases e : (ripple h (digits h k) (zero h) true).value.2 with
  | false => rw [e,show bit false = 0 from rfl,mul_zero] at eq; omega
  | true => rw [e,show bit true = 1 from rfl,mul_one] at eq; omega

/-- No carry in. A carry out therefore means strictly earlier.
The low word then gives the displacement from the newest result. -/
def distance (x y : Bus h) : Output (Bus h × Bool) :=
  let inv := invert h y
  let z := ripple h x inv.value false
  ⟨z.value,inv.gates+z.gates⟩

theorem distance_gates (x y : Bus h) : (distance x y).gates = 6*h := by
  simp only [distance,ripple_gates,invert]
  omega

theorem distance_spec (fit : k < 2^h) (small : i < 2^h) :
    let d := (distance (digits h k) (digits h i)).value
    (i < k → d = (digits h (k-(i+1)),true)) ∧ (¬ i < k → d.2 = false) := by
  intro d
  have eq : number h d.1 + 2^h * bit d.2 =
      number h (digits h k) + number h (invert h (digits h i)).value + bit false :=
    ripple_spec h (digits h k) (invert h (digits h i)).value false
  have inv := invert_spec h (digits h i)
  rw [number_digits _ _ fit,show bit false = 0 from rfl] at eq
  rw [number_digits _ _ small] at inv
  have low := number_lt h d.1
  cases e : d.2 with
  | false =>
    rw [e,show bit false = 0 from rfl,mul_zero] at eq
    exact ⟨fun lt => by omega,fun _ => rfl⟩
  | true =>
    rw [e,show bit true = 1 from rfl,mul_one] at eq
    refine ⟨fun lt => Prod.ext ?_ e,fun bad => by omega⟩
    apply number_injective h
    change number h d.1 = number h (digits h (k-(i+1)))
    rw [number_digits h (k-(i+1)) (by omega)]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.number_injective
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.strict_capacity
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.tick_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.tick_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.distance_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.distance_spec
