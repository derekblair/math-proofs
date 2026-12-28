import URMLinkCounter
import URMRoutingFields
import URMCounterAdapter

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
variable {d : ℕ}

/-- A step constant need only fit when the second tag has a one.
In particular there is no hypothesis on its size for an empty tag. -/
theorem add_digits {x y : ℕ} (fit : x+y < 2^d) :
    (add d (digits d x) (digits d y)).value = digits d (x+y) := by
  have left := number_digits d x (by omega)
  have right := number_digits d y (by omega)
  apply Linker.number_injective d
  have bound : number d (digits d x) + number d (digits d y) < 2^d := by
    rw [left,right]
    exact fit
  rw [Routing.add_exact _ _ bound,left,right,number_digits _ _ fit]

/-- The all-ones bus is constant wiring. Carry out means the
remaining length was positive, so the low word can be used again. -/
def down (x : Bus d) := (CounterTape.serial d x (fun _ => true) false).1

theorem down_ripple (x : Bus d) : down x = ripple d x (fun _ => true) false := by
  rw [down,CounterTape.serial_eq]

theorem down_gates (x : Bus d) : (down x).gates = 5*d := by
  rw [down_ripple,ripple_gates]

theorem ones_value (d : ℕ) : number d (fun _ => true) + 1 = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [number,show bit true = 1 from rfl,pow_succ]
    omega

theorem down_eq {k : ℕ} (fit : k < 2^d) :
    number d (down (digits d k)).value.1 +
      2^d * bit (down (digits d k)).value.2 + 1 = k + 2^d := by
  have eq := ripple_spec d (digits d k) (fun _ => true) false
  rw [down_ripple,eq,number_digits d k fit,show bit false = 0 from rfl,add_zero,add_assoc,ones_value]

theorem down_zero (d : ℕ) : (down (digits d 0)).value.2 = false := by
  have eq := down_eq (d := d) (k := 0) (by positivity)
  cases h : (down (digits d 0)).value.2 with
  | false => rfl
  | true =>
    simp only [h,show bit true = 1 from rfl,mul_one] at eq
    omega

theorem down_succ {k : ℕ} (fit : k+1 < 2^d) :
    (down (digits d (k+1))).value = (digits d k,true) := by
  have eq := down_eq fit
  have low := number_lt d (down (digits d (k+1))).value.1
  cases h : (down (digits d (k+1))).value.2 with
  | false =>
    simp only [h,show bit false = 0 from rfl,mul_zero] at eq
    omega
  | true =>
    simp only [h,show bit true = 1 from rfl,mul_one] at eq
    refine Prod.ext ?_ h
    apply Linker.number_injective d
    change number d (down (digits d (k+1))).value.1 = number d (digits d k)
    rw [number_digits d k (by omega)]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.add_digits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.down_ripple
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.down_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.ones_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.down_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.down_zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.down_succ
