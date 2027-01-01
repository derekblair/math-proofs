import URMFusedBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open JobTape Linker KeyBits.Canon
variable {w h n m b : ℕ}

theorem size_job (p : JobTape.Bank) (j : Linker.Task w h n m) :
    JobTape.size p ≤ JobTape.size (jobStep p j) := by
  simp only [JobTape.size,jobStep,pushTask_size,JobTape.place,List.length_cons]
  omega

theorem size_key (p : JobTape.Bank) (u : Payload b) :
    JobTape.size p ≤ JobTape.size (keyStep p u) := by
  simp only [JobTape.size,keyStep,Spool.put_eq,Spool.cells_length,List.length_cons]
  omega

theorem size_fold {α : Type} (step : JobTape.Bank → α → JobTape.Bank)
    (inc : ∀ p a, JobTape.size p ≤ JobTape.size (step p a)) (p : JobTape.Bank) (xs : List α) :
    JobTape.size p ≤ JobTape.size (xs.foldl step p) := by
  induction xs generalizing p with
  | nil => exact le_rfl
  | cons x xs ih => exact (inc p x).trans (ih (step p x))

/-- Bounds at any completed item, during either pass. The first
pass has no job words yet, even when every key is already live. -/
theorem split_space (buf : Buffer w h n m) (us vs : List (Payload b))
    (js ks : List (Linker.Task w h n m)) (len : (js++ks).length = (us++vs).length) :
    let a := us.foldl keyStep initial
    let z := js.foldl jobStep (vs.foldl keyStep a)
    JobTape.size a ≤ JobTape.size z ∧ 4*JobTape.size z ≤ (JobTape.gather buf (us++vs) (js++ks)).work := by
  intro a z
  have before := size_fold keyStep size_key a vs
  have after := size_fold jobStep size_job (vs.foldl keyStep a) js
  refine ⟨before.trans after,?_⟩
  have bound := gather_space buf (us++vs) (js++ks)
  rw [← split_feed _ _ _ len,List.foldl_append,List.foldl_append] at bound
  exact (Nat.mul_le_mul_left 4 (size_fold jobStep size_job z ks)).trans bound

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.size_job
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.size_key
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.size_fold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.split_space
