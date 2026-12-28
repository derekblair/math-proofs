import URMDeliveryBounds

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery
open Linker Linker.Allocation.Growth
variable {m : ℕ} {α : Type}

/-- The program is already written before the guard test. On
acceptance the head surcharge itself includes the guard length. -/
theorem tape_guard_paid (x : Allocation.Run m) (n g : ℕ) (s : Dense.Streams m)
    (k : Bus (m+1)) (marker move : ℕ) (select : Maps m → Measured α)
    (same : s = x.result.value.program.value) :
    s.tape.length+g ≤ invoice x n g s k marker move select := by
  have paid : s.tape.length = x.result.value.program.value.tape.length := by rw [same]
  cases h : (HeadTape.screen g s.input false).1 <;>
    simp only [invoice,Pulse.sessionBill,Pulse.session_eq,h,Bool.false_eq_true,if_false,
      if_true,HeadTape.surcharge,Allocation.cost,Producer.walkBill,Linker.bill] <;> omega

theorem add_delivery {k t R a b c d : ℕ} (two : 2 ≤ R) (B : ℕ)
    (x : Allocation.Run m) (n g : ℕ) (s : Dense.Streams m) (sel : Bus (m+1))
    (marker move : ℕ) (select : Maps m → Measured α)
    (same : s = x.result.value.program.value) (input : s.input.length = g+bankSize n m)
    (hB : B ≤ R) (bank : bankSize n m+1 ≤ R)
    (old : a+(b+(c+(d+invoice x n g s sel marker move select))) ≤ ceiling k t R) :
    deliveryFee B s+(a+(b+(c+(d+invoice x n g s sel marker move select)))) ≤
      ceiling (Memory.degree k 0+5) t R := by
  have codes := tape_guard_paid x n g s sel marker move select same
  have edges : m ≤ bankSize n m := by
    unfold bankSize
    exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  apply absorb_delivery two old
  apply deliveryFee_le s <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery.tape_guard_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery.add_delivery
