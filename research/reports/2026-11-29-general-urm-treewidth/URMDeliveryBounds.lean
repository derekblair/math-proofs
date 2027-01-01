import URMDeliveryRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery
open Forest.Stream Linker.Allocation.Growth

/-- Six generated transfers, with port costs on the three buses. -/
theorem deliveryFee_le {m B u : ℕ} (s : Dense.Streams m)
    (hB : B ≤ u) (code : s.tape.length ≤ u) (input : s.input.length ≤ u)
    (ports : m+1 ≤ u) :
    deliveryFee B s ≤ 150*(u*u)+768*u+42 := by
  have a := Memory.Frame.toll_le hB
  have b := Memory.Frame.toll_le code
  have c := Memory.Frame.toll_le input
  have d := Memory.Frame.toll_le (show m ≤ u by omega)
  have e := Memory.Frame.toll_le ports
  unfold deliveryFee busFee tapeFee
  omega

theorem absorb_delivery {k t R Z p : ℕ} (two : 2 ≤ R)
    (old : Z ≤ ceiling k t R)
    (cost : p ≤ 150*((R+Z)*(R+Z))+768*(R+Z)+42) :
    p+Z ≤ ceiling (Memory.degree k 0+5) t R := by
  have h := Memory.absorb_square two old 0
  simp only [zero_add,pow_one] at h
  have room := Spool.amplify (Memory.degree k 0) t R two
  have square : R+Z ≤ (R+Z)*(R+Z) := le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery.deliveryFee_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery.absorb_delivery
