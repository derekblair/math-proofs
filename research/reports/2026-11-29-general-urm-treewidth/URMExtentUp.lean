import URMExtentReuse

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

def sweepUp (w : Bus (n+1)) (k : Bus (m+1)) :
    List Bool → Supply → List Bool → List Bool → Bus m → Bus m →
      Measured (Bus (m+1)) → ℕ → Pulse.Trace (Bus (m+1)) × Supply
  | [], a, s, xs, _, _, acc, f =>
    (⟨acc,s,xs,f⟩,{a with paid := a.paid+1})
  | _::js, a, s, xs, q, d, acc, f =>
    let u := Pulse.shift m s
    let h := Serial.prepare u.1 q d
    let z := ask w k a h.required h.allowed
    let bit := xs.headD false
    let y := commit h bit
    let v := addOffset bit z.1.out.value acc.out.value
    sweepUp w k js z.2 u.2 xs.tail y.1.value.1 y.1.value.2
      ⟨⟨v.1.value,acc.out.gates+z.1.out.gates+y.1.gates+v.1.gates⟩,
        acc.reads+z.1.reads,acc.writes+z.1.writes⟩
      (f+(8*m+2+h.patchGates+2)+h.extra+v.2+y.2)

theorem sweepUp_eq (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1))
    (j p : ℕ) (s xs : List Bool) (q d : Bus m) (acc : Measured (Bus (m+1))) (f : ℕ) :
    sweepUp w k (marks j) ⟨marks r,t,b,p⟩ s xs q d acc f =
      (Serial.ascend (fixedTest r t b w k) j s xs q d acc f,
       ⟨marks r,t,b,p+j*(5*r+1+3)+1⟩) := by
  induction j generalizing p s xs q d acc f with
  | zero => simp [marks,sweepUp,Serial.ascend]
  | succ j ih =>
    simp only [marks_succ j,sweepUp,ask_eq,ih,Serial.ascend,step_paid]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.sweepUp_eq
