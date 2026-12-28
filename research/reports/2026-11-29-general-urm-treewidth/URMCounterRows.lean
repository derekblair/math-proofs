import URMTableWordPrice
import URMTableChildPrice
import URMTableTagPrice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
open KeyBits KeyBits.Canon URMChoice
variable {b : ℕ} {R : Type}

/-- Probes do not count either dimension. They advance the width
register at each second-tag one and test the final carry. -/
def probeExtra (u : State b) :=
  extraCost (probeWidth b) * (u.2.1 + rowWidth b u.1 u.2.1 + 1)

/-- Raw, child and description rows also increment the two counters. -/
def rowExtra (u : State b) :=
  extraCost (depth b) * (u.1+u.2.1) + probeExtra u

theorem probe_le (u : State b) : probeExtra u ≤ 8*widthGates u := by
  rw [probeExtra,widthGates,← mul_assoc 8]
  exact Nat.mul_le_mul_right _ (extra_le _)

theorem row_le (u : State b) : rowExtra u ≤ 8*Raw.gates u := by
  rw [rowExtra,Raw.gates,mul_add 8,← mul_assoc 8]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (extra_le _)) (probe_le u)

theorem row_sum (us : List (State b)) :
    (us.map rowExtra).sum ≤ 8*(us.map Raw.gates).sum := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add]
    exact Nat.add_le_add (row_le u) ih

/-- Stop at the first hit, without charging the uninspected suffix. -/
theorem seek_le (u : State b) (xs : Rows (State b) R) :
    probeSum probeExtra u xs ≤ 8*probeSum widthGates u xs := by
  induction xs with
  | nil => simp [probeSum]
  | cons p xs ih =>
    obtain ⟨v,x⟩ := p
    rw [probeSum,probeSum,mul_add]
    apply Nat.add_le_add (probe_le v)
    by_cases h : u = v
    · simp only [if_pos h,mul_zero,le_refl]
    · simpa only [if_neg h] using ih

theorem collect_le [CommRing R] (xs : Rows (State b) R) :
    collectionSum probeExtra xs ≤ 8*collectionSum widthGates xs := by
  induction xs with
  | nil => simp [collectionSum]
  | cons p xs ih =>
    obtain ⟨u,x⟩ := p
    rw [collectionSum,collectionSum,mul_add]
    exact Nat.add_le_add ih (seek_le u _)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.probe_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.row_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.row_sum
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.seek_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.collect_le
