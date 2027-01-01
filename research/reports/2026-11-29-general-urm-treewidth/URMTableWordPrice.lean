import URMTableWordStack
import URMTableCollection

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits.Canon Linker.Producer URMChoice Assembly
variable {b : ℕ} {R : Type}

theorem probeWidth_bound (u : State b) (xs : Rows (State b) R) (good : Sound xs) :
    probeSum widthGates u xs ≤ probes u xs * widthLimit b := by
  induction xs with
  | nil => simp [probeSum,probes]
  | cons p xs ih =>
    obtain ⟨v,x⟩ := p
    have head := widthGates_bound v (good (v,x) (by simp))
    have rest := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
    by_cases hit : u = v
    · simpa only [probeSum,probes,if_pos hit,one_mul,add_zero] using head
    · simp only [probeSum,probes,if_neg hit,Nat.succ_mul]
      rw [add_comm (widthGates v)]
      exact Nat.add_le_add rest head

theorem collectionWidth_bound [CommRing R] (xs : Rows (State b) R) (good : Sound xs) :
    collectionSum widthGates xs ≤ comparisons xs * widthLimit b := by
  induction xs with
  | nil => simp [collectionSum,comparisons]
  | cons p xs ih =>
    obtain ⟨u,x⟩ := p
    have rest : Sound xs := fun y hy => good y (List.mem_cons_of_mem _ hy)
    rw [collectionSum,comparisons,add_mul]
    exact Nat.add_le_add (ih rest) (probeWidth_bound u _ (sound_collect rest))

/-- Price the same raw states and same first-hit prefixes as in
the comparison bound. No overhead at the empty table stop. -/
def nodeWidth (m : ℕ) (t : Tree b) :=
  collectionSum widthGates (incoming (compile (base m : Word m) t))

theorem wordStack_raw (m : ℕ) (t : Tree b) :
    wordStack b (pile (rawStates m t) [false]) = ⟨gatherTape (rawStates m t),nodeWidth m t⟩ := by
  let X := (base m : Word m)
  have good : Sound (mapKeys labelOf (rawRows X t)) := by
    rw [incoming_labels]
    exact incoming_good X t
  have eq := wordStack_eq (rawRows X t) good
  rw [incoming_labels] at eq
  exact eq

theorem nodeWidth_bound (m : ℕ) (t : Tree b) :
    nodeWidth m t ≤ widthLimit b * 2^(attemptBits b + attemptBits b) := by
  let X := (base m : Word m)
  have cap : comparisons (incoming (compile X t)) ≤ 2^(attemptBits b + attemptBits b) := by
    rw [pow_add]
    exact (collection_bound X t).trans (Nat.mul_le_mul (attempts_power b) (states_attempt_power b))
  rw [mul_comm]
  exact (collectionWidth_bound _ (incoming_good X t)).trans (Nat.mul_le_mul_right _ cap)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probeWidth_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.collectionWidth_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordStack_raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.nodeWidth_bound
