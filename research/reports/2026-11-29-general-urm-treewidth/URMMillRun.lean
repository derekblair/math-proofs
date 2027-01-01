import URMMillProduct
import URMMillOrder

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

variable {d r : ℕ}

def start (xs ys : List Bool) (f : Words) := mount .load (input xs ys) f

theorem run_spec (x : Bus d) (y : Bus r) (f : Words) :
    let s := start (List.ofFn x) (List.ofFn y) f
    let a := output (List.ofFn (multiply d x r y).value)
    ∃ g, Path s (steps d r) (price d r) (mount .halt a g) ∧
      run s 0 0 = (mount .halt a g,steps d r,price d r) := by
  obtain ⟨g,tr⟩ := product_path x y f
  exact ⟨g,tr,by simpa only [zero_add] using tr.run_eq rfl 0 0⟩

def times (xs ys : List Bool) : List Bool × ℕ :=
  let z := run (start xs ys empty) 0 0
  (z.1.acc.live,z.2.2)

theorem times_spec (x : Bus d) (y : Bus r) :
    times (List.ofFn x) (List.ofFn y) =
      (List.ofFn (multiply d x r y).value,price d r) := by
  obtain ⟨_,_,eq⟩ := run_spec x y empty
  rw [times,eq] <;> rfl

theorem histogram_product (m : ℕ) (x y : Bus (width m)) :
    let z := times (List.ofFn x) (List.ofFn y)
    ∃ a : Bus (width m), z.1 = List.ofFn a ∧
      Circuit.decode m a = Circuit.decode m x * Circuit.decode m y ∧
      z.2 ≤ timesFee (width m) (width m) := by
  rw [times_spec]
  exact ⟨_,rfl,(word_ops m x y).2.2.1,price_le _ _⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.run_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.times_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.histogram_product
