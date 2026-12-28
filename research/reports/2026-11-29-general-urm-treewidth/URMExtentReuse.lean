import URMExtentSession

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Memory.Frame (marks)
variable {n m : ℕ}

/-- The two returned data tapes and the returned block clock form
the entire reusable input of the next conditioned evaluation. -/
structure Supply where
  clock : List Bool
  code : List Bool
  bank : List Bool
  paid : ℕ

def ask (w : Bus (n+1)) (k : Bus (m+1)) (s : Supply) (q d : Bus m) :
    Measured (Bus (m+1)) × Supply :=
  let z := probe s.clock s.code s.bank w k q d
  (z.1.test,⟨z.2.1,z.1.code,z.1.bank,s.paid+(z.2.2+3)⟩)

def fixedTest (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1)) : Test m :=
  fun q d => (Serial.trial n m r t b w k q d).test

/-- The three extra operations read and pop one decision mark. -/
theorem ask_eq (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1))
    (p : ℕ) (q d : Bus m) :
    ask w k ⟨marks r,t,b,p⟩ q d =
      (fixedTest r t b w k q d,⟨marks r,t,b,p+(5*r+1+3)⟩) := by
  simp only [ask,probe_eq,fixedTest,Serial.trial_eq]

theorem step_paid (p j r : ℕ) :
    p+(5*r+1+3)+j*(5*r+1+3)+1 = p+(j+1)*(5*r+1+3)+1 := by
  rw [Nat.succ_mul]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.ask_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.step_paid
