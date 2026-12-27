import URMForestGroups
import URMProducerTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Linker Linker.Producer KeyBits.Canon
variable {α : Type} {b w n m : ℕ}

/-- Share the list of trial results between the data and gate counters. -/
def batches (xs : List (State b)) (step : State b → Output (BranchGroup b α)) :
    Output (BranchGroup b (List α)) :=
  let ts := xs.map step
  let gs := ts.map Output.value
  ⟨⟨gs.flatMap BranchGroup.states,gs.map BranchGroup.actions,(gs.map BranchGroup.visits).sum⟩,
    (ts.map Output.gates).sum⟩

theorem batches_value (xs : List (State b)) (step : State b → Output (BranchGroup b α)) :
    (batches xs step).value = across xs (fun x => (step x).value) := by
  simp only [batches,across,List.map_map,Function.comp_def]

theorem batches_bound (xs : List (State b)) (step : State b → Output (BranchGroup b α))
    (good : ∀ x ∈ xs, Good x) (ok : ∀ x, Good x → Within (step x)) :
    Within (batches xs step) := by
  induction xs with
  | nil => simp [Within,batches]
  | cons x xs ih =>
    have head := ok x (good x (by simp))
    have tail := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
    simp only [Within,batches,List.map_cons,List.sum_cons,add_mul] at head tail ⊢
    exact Nat.add_le_add head tail

def close (gates visits extra : ℕ) (gs : Output (BranchGroup b α))
    (make : List (Payload b) → α → Script b w n m) : Output (Generated b w n m) :=
  ⟨closeNode gates visits gs.value make,extra+gs.gates⟩

def Bounded (z : Output (Generated b w n m)) := z.gates ≤ z.value.visits * visitLimit b

theorem close_bound {gates visits extra : ℕ} {gs : Output (BranchGroup b α)}
    {make : List (Payload b) → α → Script b w n m}
    (prev : extra ≤ visits * visitLimit b) (next : Within gs) :
    Bounded (close gates visits extra gs make) := by
  simp only [Bounded,close,closeNode,add_mul]
  exact Nat.add_le_add prev next

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.batches_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.batches_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.close_bound
