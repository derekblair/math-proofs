import URMForestGroups
import URMProducerTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Linker Linker.Producer KeyBits.Canon
variable {α : Type} {b w n m : ℕ}

/-- Each occurrence contributes its own gates, bit transfers and code
loop observations, even when several rows have the same value. -/
def batches (xs : List (State b)) (step : State b → Tally (BranchGroup b α)) :
    Tally (BranchGroup b (List α)) :=
  let ts := xs.map step
  let gs := ts.map Tally.value
  ⟨⟨gs.flatMap BranchGroup.states,gs.map BranchGroup.actions,(gs.map BranchGroup.visits).sum⟩,
    (ts.map Tally.gates).sum,(ts.map Tally.traffic).sum,(ts.map Tally.control).sum⟩

theorem batches_value (xs : List (State b)) (step : State b → Tally (BranchGroup b α)) :
    (batches xs step).value = across xs (fun x => (step x).value) := by
  simp only [batches,across,List.map_map,Function.comp_def]

theorem batches_bound (xs : List (State b)) (step : State b → Tally (BranchGroup b α))
    (good : ∀ x ∈ xs, Good x) (ok : ∀ x, Good x → Within (step x)) :
    Within (batches xs step) := by
  induction xs with
  | nil => simp [Within,VisitBudget,batches]
  | cons x xs ih =>
    have head := ok x (good x (by simp))
    have tail := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
    simp only [Within,batches,List.map_cons,List.sum_cons] at head tail ⊢
    exact VisitBudget.add head tail

def close (gates visits extra bits control : ℕ) (gs : Tally (BranchGroup b α))
    (make : List (Payload b) → α → Script b w n m) : Tally (Generated b w n m) :=
  ⟨closeNode gates visits gs.value make,extra+gs.gates,bits+gs.traffic,control+gs.control⟩

def Bounded (z : Tally (Generated b w n m)) :=
  VisitBudget b z.value.visits z.gates z.traffic z.control

theorem close_bound {gates visits extra bits control : ℕ} {gs : Tally (BranchGroup b α)}
    {make : List (Payload b) → α → Script b w n m}
    (prev : VisitBudget b visits extra bits control)
    (next : Within gs) :
    Bounded (close gates visits extra bits control gs make) := by
  simp only [Bounded,close,closeNode]
  unfold Within at next
  exact VisitBudget.add prev next

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.batches_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.batches_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.close_bound
