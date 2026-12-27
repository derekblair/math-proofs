import URMTableCollection
import URMForestGroups

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
variable {b : ℕ} {α : Type}

/-- Charge table positions independently of proposals. A stop is read
even when the list is empty and the group has no candidate visits. -/
def ScanBudget (b slots visits gates traffic control : ℕ) :=
  gates ≤ visits * visitLimit b ∧
  traffic ≤ visits * CodeGen.trafficLimit b + slots * TableTape.transfers b ∧
  control ≤ visits * 7 + slots * TableTape.insertTests b

theorem ScanBudget.add {i j n m g h t u c d : ℕ}
    (left : ScanBudget b i n g t c) (right : ScanBudget b j m h u d) :
    ScanBudget b (i+j) (n+m) (g+h) (t+u) (c+d) := by
  simp only [ScanBudget,add_mul] at left right ⊢
  obtain ⟨lg,lt,lc⟩ := left
  obtain ⟨rg,rt,rc⟩ := right
  exact ⟨Nat.add_le_add lg rg,by omega,by omega⟩

theorem ScanBudget.mono {i j n g t c : ℕ} (le : i ≤ j)
    (h : ScanBudget b i n g t c) : ScanBudget b j n g t c :=
  ⟨h.1,h.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _),
    h.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)⟩

def Scanned (slots : ℕ) (z : Tally (Linker.Producer.BranchGroup b α)) :=
  ScanBudget b slots z.value.visits z.gates z.traffic z.control

theorem Within.scanned {z : Tally (Linker.Producer.BranchGroup b α)} (h : Within z) :
    Scanned 0 z := by
  simpa only [Scanned,ScanBudget,Within,VisitBudget,zero_mul,add_zero] using h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.ScanBudget.add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.ScanBudget.mono
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Within.scanned
