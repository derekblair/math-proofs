import URMTableBudget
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
    {inner : ℕ} (good : ∀ x ∈ xs, Good x) (ok : ∀ x, Good x → Scanned inner (step x)) :
    Scanned (xs.length * inner) (batches xs step) := by
  induction xs with
  | nil => simp [Scanned,ScanBudget,batches]
  | cons x xs ih =>
    have head := ok x (good x (by simp))
    have tail := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,Nat.succ_mul,add_comm (xs.length*inner)]
    simp only [Scanned,batches,List.map_cons,List.sum_cons] at head tail ⊢
    exact ScanBudget.add head tail

/-- The same reader handles the outer and inner tables. Each invocation
stages its own whole list, even if it contributes no actions. -/
def scanBatches (xs : List (State b)) (step : State b → Tally (BranchGroup b α)) :
    Tally (BranchGroup b (List α)) :=
  let r := TableTape.stage xs
  let z := batches r.value step
  ⟨z.value,z.gates,r.traffic+z.traffic,r.control+z.control⟩

theorem scanBatches_value (xs : List (State b)) (step : State b → Tally (BranchGroup b α)) :
    (scanBatches xs step).value = across xs (fun x => (step x).value) := by
  simp only [scanBatches,TableTape.stage_eq,batches_value]

theorem scanBatches_bound (xs : List (State b)) (step : State b → Tally (BranchGroup b α))
    {inner : ℕ} (good : ∀ x ∈ xs, Good x) (len : xs.length ≤ states b)
    (ok : ∀ x, Good x → Scanned inner (step x)) :
    Scanned (TableTape.positions b inner) (scanBatches xs step) := by
  have data := batches_bound xs step good ok
  obtain ⟨bits,tests⟩ := TableTape.stage_cost xs good
  have cap : xs.length+1 + xs.length*inner ≤ TableTape.positions b inner :=
    Nat.add_le_add (Nat.add_le_add_right len 1) (Nat.mul_le_mul_right inner len)
  unfold Scanned at data ⊢
  apply ScanBudget.mono cap
  simp only [scanBatches,TableTape.stage_eq,ScanBudget,add_mul] at data bits tests ⊢
  omega

theorem single_bound (xs : List (State b)) (step : State b → Tally (BranchGroup b α))
    (good : ∀ x ∈ xs, Good x) (len : xs.length ≤ states b)
    (ok : ∀ x, Good x → Within (step x)) :
    Scanned (TableTape.nodeLimit b) (scanBatches xs step) :=
  ScanBudget.mono (TableTape.single_limit b)
    (scanBatches_bound xs step good len (fun x h => (ok x h).scanned))

theorem pair_bound (xs ys : List (State b)) (step : State b → State b → Tally (BranchGroup b α))
    (gx : ∀ x ∈ xs, Good x) (gy : ∀ y ∈ ys, Good y)
    (lx : xs.length ≤ states b) (ly : ys.length ≤ states b)
    (ok : ∀ x y, Good x → Good y → Within (step x y)) :
    Scanned (TableTape.nodeLimit b) (scanBatches xs fun x => scanBatches ys (step x)) :=
  ScanBudget.mono (TableTape.joint_limit b)
    (scanBatches_bound xs _ gx lx fun x hx =>
      scanBatches_bound ys (step x) gy ly fun y hy => (ok x y hx hy).scanned)

def close (gates visits extra bits control : ℕ) (gs : Tally (BranchGroup b α))
    (make : List (Payload b) → α → Script b w n m) : Tally (Generated b w n m) :=
  ⟨closeNode gates visits gs.value make,extra+gs.gates,bits+gs.traffic,control+gs.control⟩

def Bounded (slots : ℕ) (z : Tally (Generated b w n m)) :=
  ScanBudget b slots z.value.visits z.gates z.traffic z.control

theorem close_bound {gates visits extra bits control slots : ℕ} {gs : Tally (BranchGroup b α)}
    {make : List (Payload b) → α → Script b w n m}
    (prev : ScanBudget b slots visits extra bits control)
    (next : Scanned (TableTape.nodeLimit b) gs) :
    Bounded (slots+TableTape.nodeLimit b) (close gates visits extra bits control gs make) := by
  simp only [Bounded,close,closeNode]
  unfold Scanned at next
  exact ScanBudget.add prev next

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.batches_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.batches_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.scanBatches_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.scanBatches_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.single_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.pair_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.close_bound
