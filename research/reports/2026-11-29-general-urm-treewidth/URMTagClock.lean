import URMTableCounter
import URMEdgeTapeEvents
import URMProducerTags

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
open Forest.TableTape Routing
variable {d : ℕ}

/-- Both signs of update go through the same serial tape adder.
The cost includes supply, the return pass and reading the low word. -/
def price (d : ℕ) := 5*d+CounterTape.extraCost d

def up (x : Bus d) := (CounterTape.serial d x (zero d) true).1.value.1

theorem up_eq (x : Bus d) : up x = (Linker.tick x).value := by
  simp only [up,CounterTape.serial_eq,Linker.tick]

theorem price_eq (x y : Bus d) (c : Bool) :
    let z := CounterTape.serial d x y c
    z.1.gates+z.2 = price d := by
  simp only [CounterTape.serial_eq,ripple_gates,price]

/-- The carry itself is the test. This descent argument also
applies to arbitrary initial wires and to the empty bus. -/
theorem falls (r : Bus d) (h : (down r).value.2 = true) :
    number d (down r).value.1 < number d r := by
  have eq := ripple_spec d r (fun _ => true) false
  rw [← down_ripple,h,show bit true = 1 from rfl,show bit false = 0 from rfl,mul_one] at eq
  have ones := ones_value d
  omega

/-- Push only the current pair. The two counters are independent:
the remaining length decrements, the right endpoint increments. -/
def row (r x y : Bus d) (s : List Bool) (p : ℕ) : List Bool × ℕ :=
  let a := down r
  if h : a.value.2 = true then
    let z := send (List.ofFn (concatenate x y)) s
    row a.value.1 x (up y) z.1 (p+price d+1+z.2+price d)
  else (s,p+price d+1)
termination_by number d r
decreasing_by exact falls r h

/-- Start each row with the previous length and with equal
endpoints. The decremented length belongs to the next row. -/
def rows (r x : Bus d) (s : List Bool) (p : ℕ) : List Bool × ℕ :=
  let a := down r
  if h : a.value.2 = true then
    let z := row r x x s (p+price d+1)
    rows a.value.1 (up x) z.1 (z.2+price d)
  else (s,p+price d+1)
termination_by number d r
decreasing_by exact falls r h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.up_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.price_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.falls
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.row
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.rows
