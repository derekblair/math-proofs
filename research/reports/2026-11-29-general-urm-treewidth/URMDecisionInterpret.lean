import URMDecisionOrder
import URMDecisionTransport

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

variable {m : ℕ}

/-- Tail recursion on the observed transition. No fuel or
initial estimate of the length is supplied. -/
def interpret (x : Machine m) (j p : ℕ) : Machine m × ℕ × ℕ :=
  match go : step x with
  | none => (x,j,p)
  | some (a,y) => interpret y (j+1) (p+a)
termination_by (level x,leftToRead x)
decreasing_by
  change Prod.Lex (· < ·) (· < ·) (level y,leftToRead y) (level x,leftToRead x)
  rcases step_lt go with lt | ⟨eq,lt⟩
  · apply Prod.Lex.left
    exact lt
  · rw [eq]
    apply Prod.Lex.right
    exact lt

theorem interpret_trace {x : Machine m} {j p : ℕ} {z : Account} (tr : Trace x j p z)
    (startJ startP : ℕ) :
    interpret x startJ startP = (.halt z,startJ+j,startP+p) := by
  induction tr generalizing startJ startP with
  | done =>
    rw [interpret]
    simp only [step,add_zero]
  | @tick x y a j p z go _ ih =>
    rw [interpret]
    simp only [go]
    rw [ih,show startJ+1+j = startJ+(j+1) by omega,add_assoc]

theorem interpret_input (t B N q m : ℕ) (xs bs : List Bool) (k : Bus (m+1)) (a : Request) :
    let z := receive t B N q m xs bs k a
    let x := Machine.build t B N q xs bs k a
    ∃ j, Trace x j (z.receipt.transfer+z.total) z ∧
      interpret x 0 0 = (.halt z,j,z.receipt.transfer+z.total) ∧ j ≤ z.decisions+3 := by
  obtain ⟨j,tr,h⟩ := receive_trace t B N q m xs bs k a
  refine ⟨j,tr,?_,h⟩
  simpa only [zero_add] using interpret_trace tr 0 0

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.interpret_trace
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.interpret_input
