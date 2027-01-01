import URMLinkCounter
import URMSequentialWalk

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Forward
open Routing
variable {w : ℕ}

theorem left_zero (x : Bus w) : (add w (zero w) x).value = x := by
  apply Linker.number_injective w
  have fit : number w (zero w) + number w x < 2^w := by
    rw [number_zero,zero_add]
    exact number_lt w x
  rw [add_exact _ _ fit,number_zero,zero_add]

theorem right_zero (x : Bus w) : (add w x (zero w)).value = x := by
  apply Linker.number_injective w
  have fit : number w x + number w (zero w) < 2^w := by
    rw [number_zero,add_zero]
    exact number_lt w x
  rw [add_exact _ _ fit,number_zero,add_zero]

/-- Move one masked contribution from the suffix to the prefix.
Each side discards its own carries, even on arbitrary probe words. -/
theorem move_offset (a : Bool) (x y z : Bus w) :
    (add w y (offset a x z).value).value =
      (add w (offset a x y).value z).value := by
  let u := (mask w a x).value
  change (add w y (add w u z).value).value = (add w (add w u y).value z).value
  apply Linker.number_injective w
  have left := add_range w u z
  have right := add_range w u y
  have lsum := add_range w y (add w u z).value
  have rsum := add_range w (add w u y).value z
  have small := number_lt w (add w y (add w u z).value).value
  have other := number_lt w (add w (add w u y).value z).value
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Forward
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Forward.left_zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Forward.right_zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Forward.move_offset
