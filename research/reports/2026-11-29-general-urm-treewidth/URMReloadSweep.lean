import URMReloadGroup
import URMAlignRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload
open Stream.Returns (Head)
variable {α : Type}

def client (b : ℕ) (c : Align.Sink α) : Slots.Client (α × ℕ) where
  insert i x := Align.send (c.add i) (insert b x).2
  pair args := Align.send c.pair (join b args).2

theorem client_eq (b : ℕ) (c : Align.Sink α) :
    client b c = Align.client b c := by
  simp only [client,Align.client,insert_eq,join_eq]

def execute (t N d : ℕ) (c : Align.Sink α) (tape : Tree (t+1) → List Bool) (x : Head) (z : α) :=
  (Slots.fromInput t N d (client (t+1) c) tape x (z,0)).map Align.report

/-- Full sweep equality, including all modeled work. This holds
before requiring a correct table supply or well-formed prefix. -/
theorem execute_eq (t N d : ℕ) (c : Align.Sink α) (tape : Tree (t+1) → List Bool)
    (x : Head) (z : α) :
    execute t N d c tape x z = Align.execute t N d c tape x z := by
  rw [execute,client_eq,Align.execute]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.client_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.execute_eq
