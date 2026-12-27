import URMForestGroups
import URMProducerTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Linker Linker.Producer KeyBits.Canon
variable {α : Type} {b w n m : ℕ}

/-- Share the list of trial results between the data, gate and transfer counters. -/
def batches (xs : List (State b)) (step : State b → Tally (BranchGroup b α)) :
    Tally (BranchGroup b (List α)) :=
  let ts := xs.map step
  let gs := ts.map Tally.value
  ⟨⟨gs.flatMap BranchGroup.states,gs.map BranchGroup.actions,(gs.map BranchGroup.visits).sum⟩,
    (ts.map Tally.gates).sum,(ts.map Tally.traffic).sum⟩

theorem batches_value (xs : List (State b)) (step : State b → Tally (BranchGroup b α)) :
    (batches xs step).value = across xs (fun x => (step x).value) := by
  simp only [batches,across,List.map_map,Function.comp_def]

theorem batches_bound (xs : List (State b)) (step : State b → Tally (BranchGroup b α))
    (good : ∀ x ∈ xs, Good x) (ok : ∀ x, Good x → Within (step x)) :
    Within (batches xs step) := by
  induction xs with
  | nil => simp [Within,batches]
  | cons x xs ih =>
    have head := ok x (good x (by simp))
    have tail := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
    simp only [Within,batches,List.map_cons,List.sum_cons,add_mul] at head tail ⊢
    exact ⟨Nat.add_le_add head.1 tail.1,Nat.add_le_add head.2 tail.2⟩

def close (gates visits extra bits : ℕ) (gs : Tally (BranchGroup b α))
    (make : List (Payload b) → α → Script b w n m) : Tally (Generated b w n m) :=
  ⟨closeNode gates visits gs.value make,extra+gs.gates,bits+gs.traffic⟩

def Bounded (z : Tally (Generated b w n m)) :=
  z.gates ≤ z.value.visits * visitLimit b ∧
    z.traffic ≤ z.value.visits * CodeGen.trafficLimit b

theorem close_bound {gates visits extra bits : ℕ} {gs : Tally (BranchGroup b α)}
    {make : List (Payload b) → α → Script b w n m}
    (prev : extra ≤ visits * visitLimit b ∧ bits ≤ visits * CodeGen.trafficLimit b)
    (next : Within gs) :
    Bounded (close gates visits extra bits gs make) := by
  simp only [Bounded,close,closeNode,add_mul]
  exact ⟨Nat.add_le_add prev.1 next.1,Nat.add_le_add prev.2 next.2⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.batches_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.batches_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.close_bound
