import URMSequentialProbe

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing

/-- Specification of consecutive regions in the residue tape. -/
def region (x : ℕ → Bool) (o d : ℕ) := List.ofFn (slice x o d)

theorem region_add (x : ℕ → Bool) (a b : ℕ) :
    region x 0 (a+b) = region x 0 a ++ region x a b := by
  unfold region
  apply List.ext_getElem
  · simp
  intro i hi hj
  by_cases h : i < a
  · rw [List.getElem_append_left (by simpa using h :
      i < (List.ofFn (slice x 0 a)).length)]
    simp [slice]
  · have le : a ≤ i := Nat.le_of_not_lt h
    rw [List.getElem_append_right (by simpa using le :
      (List.ofFn (slice x 0 a)).length ≤ i)]
    simp [slice,Nat.add_sub_of_le le]

theorem region_full {d : ℕ} (x : Bus d) :
    region (paddedBits x) 0 d = List.ofFn x := by
  have e : slice (paddedBits x) 0 d = x := by
    funext i
    simp [slice,paddedBits,i.isLt]
  rw [region,e]

/-- Append the last selector and field to a shorter prefix. -/
theorem region_flag (k : ℕ → Bool) (j : ℕ) :
    region k 0 (j+1) = region k 0 j ++ [k j] := by
  rw [region_add]
  simp [region,List.ofFn_succ,slice]

theorem region_field (m : ℕ) (x : Bus (width m)) (j : ℕ) (h : j < m+1) :
    region (paddedBits x) 0 ((m+1)*(j+1)) =
      region (paddedBits x) 0 ((m+1)*j) ++ List.ofFn (fields m x j) := by
  rw [Nat.mul_succ (m+1) j,region_add,fields,dif_pos h] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.region_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.region_full
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.region_flag
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.region_field
