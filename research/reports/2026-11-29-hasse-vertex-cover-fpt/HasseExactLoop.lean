import HasseReturnInduction

/-! An exact continuation interface for the return loop. The next
iteration can belong to a different frame, so a child is charged only
up to the deposit of its answer. Its caller pays for the next handler. -/
namespace HasseCounting.Stack.SampleSweep.Clock

def Prefix (k : Bool → Flow Reg) (s t : Store Reg) (b : ℕ) : Prop :=
  ∀ u n, Runs (returnLoop k) t u n → Runs (returnLoop k) s u (b+n)

def Then (next : Bool → Flow Reg) (f : Flow Reg) (s t : Store Reg) (n : ℕ) : Prop :=
  ∃ u a b, a+b = n ∧ Runs f s u a ∧ Prefix (handlers next) u t b

/-- The issue code pays for both tag bits. The child pays for the
descent, any nested calls, the rewind, return tests and deposit. -/
def Child (next : Bool → Flow Reg) (cell : Bool) (s t : Store Reg) (c : ℕ) : Prop :=
  ∀ u n, Then next (next cell) t u n →
    Prefix (handlers next) (marked (tagged s cell)) u (c+n)

variable {k next : Bool → Flow Reg} {s t u : Store Reg} {a b : ℕ} {p q : Flow Reg}

theorem Prefix.trans (h : Prefix k s t a) (g : Prefix k t u b) :
    Prefix k s u (a+b) := by
  intro v n rest
  rw [Nat.add_assoc]
  exact h _ _ (g _ _ rest)

theorem Then.finish (run : Runs p s t a) : Then next p s t a := by
  refine ⟨t,a,0,Nat.add_zero _,run,?_⟩
  intro v n rest
  rwa [Nat.zero_add]

theorem Then.prepend (run : Runs p s t a) (rest : Then next q t u b) :
    Then next (.seq p q) s u (a+b) := by
  obtain ⟨v,i,j,eq,h,g⟩ := rest
  exact ⟨v,a+i,j,by rw [Nat.add_assoc,eq],run.seq h,g⟩

theorem Then.congr (run : Then next p s t a) (eq : a = b) :
    Then next p s t b := eq ▸ run

end HasseCounting.Stack.SampleSweep.Clock
