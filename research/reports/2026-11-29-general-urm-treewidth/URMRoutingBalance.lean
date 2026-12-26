import URMRoutingCount

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
variable {d : ℕ}

/-- The carry selects inclusion. On exclusion the original
index passes through the switch unchanged. -/
def balance (x y : Bus d) : Output (Bus d × Bool) :=
  let inv := invert d y
  let sub := ripple d x inv.value true
  let next := selectBus d sub.value.2 sub.value.1 x
  ⟨(next.value,sub.value.2),inv.gates + sub.gates + next.gates⟩

theorem balance_gates (x y : Bus d) : (balance x y).gates = 9*d := by
  simp only [balance,ripple_gates,invert,selectBus]
  omega

theorem balance_cases (x y : Bus d) :
    (number d x < number d y ∧ (balance x y).value.2 = false ∧
      number d (balance x y).value.1 = number d x) ∨
    (number d y ≤ number d x ∧ (balance x y).value.2 = true ∧
      number d (balance x y).value.1 = number d x - number d y) := by
  let z := ripple d x (invert d y).value true
  have eq : number d z.value.1 + 2^d * bit z.value.2 =
      number d x + number d (invert d y).value + 1 :=
    ripple_spec d x (invert d y).value true
  have inv := invert_spec d y
  have low := number_lt d z.value.1
  cases h : z.value.2 with
  | false =>
    rw [h,show bit false = 0 from rfl,mul_zero] at eq
    refine Or.inl ⟨by omega,h,?_⟩
    change number d (selectBus d z.value.2 z.value.1 x).value = _
    rw [selectBus_spec,h,if_neg Bool.false_ne_true]
  | true =>
    rw [h,show bit true = 1 from rfl,mul_one] at eq
    refine Or.inr ⟨by omega,h,?_⟩
    change number d (selectBus d z.value.2 z.value.1 x).value = _
    rw [selectBus_spec,h,if_pos rfl]
    omega

/-- On the inverse pass an included edge contributes the entire
exclusion count. Each suffix is accumulated in the same width. -/
def offset (a : Bool) (x y : Bus d) : Output (Bus d) :=
  let v := mask d a x
  let z := add d v.value y
  ⟨z.value,v.gates + z.gates⟩

theorem offset_gates (a : Bool) (x y : Bus d) : (offset a x y).gates = 6*d := by
  simp only [offset,mask,add_gates]
  omega

theorem offset_value (a : Bool) (x y : Bus d)
    (fit : bit a * number d x + number d y < 2^d) :
    number d (offset a x y).value = bit a * number d x + number d y := by
  change number d (add d (mask d a x).value y).value = _
  have h : number d (mask d a x).value + number d y < 2^d := by
    rw [mask_spec]
    exact fit
  rw [add_exact _ _ h,mask_spec]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.balance_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.balance_cases
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.offset_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.offset_value
