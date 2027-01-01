import URMDecisionMachine

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

variable {m : ℕ}

/-- No bound on the number of decisions is needed until after
screening, when the mark tape is actually available. -/
def level : Machine m → ℕ
  | .build .. => 4
  | .send .. => 3
  | .check .. => 2
  | .walk .. => 1
  | .halt _ => 0

def leftToRead : Machine m → ℕ
  | .walk _ _ h _ => h.live.length
  | _ => 0

theorem step_lt {x y : Machine m} {p : ℕ} (go : step x = some (p,y)) :
    level y < level x ∨ (level y = level x ∧ leftToRead y < leftToRead x) := by
  cases x with
  | halt => cases go
  | build =>
    simp only [step] at go
    cases go
    exact Or.inl (show 3 < 4 by decide)
  | send =>
    simp only [step] at go
    cases go
    exact Or.inl (show 2 < 3 by decide)
  | check bs t input force permit k a fee =>
    cases bad : (walkScreen bs input force).check.bad <;>
      simp only [step,bad,Bool.false_eq_true,if_false,if_true] at go <;>
      cases go <;> left <;> simp only [level] <;> omega
  | walk out fee h v =>
    obtain ⟨xs,f⟩ := h
    cases xs with
    | nil =>
      simp only [step,getBit] at go
      cases go
      exact Or.inl (show 0 < 1 by decide)
    | cons b xs =>
      simp only [step,getBit] at go
      cases go
      exact Or.inr ⟨rfl,Nat.lt_succ_self xs.length⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.step_lt
