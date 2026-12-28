import URMFrameNode

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest Forest.TableTape KeyBits.Canon Linker.Producer URMChoice
variable {b : ℕ} {R : Type}

theorem rawCost_le (us : List (Program.State b)) (ok : ∀ u ∈ us, Good (labelOf u)) :
    rawCost us ≤ us.length * allowance b := by
  unfold rawCost
  calc
    _ ≤ (us.map fun _ => allowance b).sum :=
      List.sum_le_sum fun u hu => payment_le u (ok u hu)
    _ = _ := by simp

theorem childCost_le (m : ℕ) (t : Tree b) :
    childCost (keys m t) ≤ (keys m t).length * (2*allowance b) := by
  rw [childCost_eq,Child.twice,mul_left_comm _ 2 (allowance b)]
  exact Nat.mul_le_mul_left 2
    (rawCost_le _ (fun u hu => Child.label_good u (rows_good m t u hu)))

theorem children_le (m : ℕ) (t : Tree b) :
    Child.scans m childCost t ≤ Child.scans m List.length t * (2*allowance b) := by
  cases t with
  | empty => simp only [Child.scans,zero_mul,le_refl]
  | add _ t | drop _ t | edge _ _ _ _ _ t => exact childCost_le m t
  | join l r =>
    simp only [Child.scans,add_mul,mul_assoc]
    exact Nat.add_le_add (childCost_le m l) (Nat.mul_le_mul_left _ (childCost_le m r))

theorem probes_le (u : Program.State b) (xs : Rows (Program.State b) R) (good : Sound xs) :
    probeSum payment u xs ≤ probes u xs * allowance b := by
  induction xs with
  | nil => simp [probeSum,probes]
  | cons p xs ih =>
    obtain ⟨v,x⟩ := p
    have head := payment_le v (Child.label_good v (good (v,x) (by simp)))
    have rest := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
    by_cases hit : u = v
    · simpa only [probeSum,probes,if_pos hit,one_mul,add_zero] using head
    · simp only [probeSum,probes,if_neg hit,Nat.succ_mul]
      rw [add_comm (payment v)]
      exact Nat.add_le_add rest head

theorem collection_le [CommRing R] (xs : Rows (Program.State b) R) (good : Sound xs) :
    collectionSum payment xs ≤ comparisons xs * allowance b := by
  induction xs with
  | nil => simp [collectionSum,comparisons]
  | cons p xs ih =>
    obtain ⟨u,x⟩ := p
    have rest : Sound xs := fun y hy => good y (List.mem_cons_of_mem _ hy)
    rw [collectionSum,comparisons,add_mul]
    exact Nat.add_le_add (ih rest) (probes_le u _ (sound_collect rest))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.rawCost_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.childCost_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.children_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.probes_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.collection_le
