import URMCounterPorts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
variable {d : ℕ}

/-- The zero-width instance forwards just the carry and never
initializes tapes. This is specialization on the port width. -/
def serial : (k : ℕ) → Bus k → Bus k → Bool → Output (Bus k × Bool) × ℕ
  | 0, _, _, c => (⟨(fun _ => false,c),0⟩,0)
  | _+1, x, y, c => run x y c

def extraCost : ℕ → ℕ
  | 0 => 0
  | k+1 => 26*(k+1)+10

theorem serial_eq (x y : Bus d) (c : Bool) :
    serial d x y c = (ripple d x y c,extraCost d) := by
  cases d with
  | zero => rfl
  | succ => exact run_eq x y c

theorem extra_le (d : ℕ) : extraCost d ≤ 8*(5*d) := by
  cases d <;> simp only [extraCost] <;> omega

theorem serial_budget (x y : Bus d) (c : Bool) :
    let z := serial d x y c
    z.1.gates + z.2 ≤ 9*z.1.gates := by
  simp only [serial_eq,ripple_gates]
  have h := extra_le d
  omega

def low (x y : Bus d) : Output (Bus d) :=
  let a := (serial d x y false).1
  ⟨a.value.1,a.gates⟩

theorem low_eq (x y : Bus d) : low x y = add d x y := by
  simp only [low,serial_eq,add]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.serial_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.extra_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.serial_budget
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.low_eq
