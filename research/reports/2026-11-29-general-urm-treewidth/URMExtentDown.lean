import URMExtentReuse

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

def sweepDown (w : Bus (n+1)) (k : Bus (m+1)) :
    List Bool → Supply → List Bool → Bus m → Bus m → Bus (m+1) → ℕ → ℕ → ℕ → ℕ →
      Pulse.Trace (Bus m) × Supply
  | [], a, s, q, _, _, g, l, v, f =>
    (⟨⟨⟨q,g⟩,l,v⟩,s,[],f⟩,{a with paid := a.paid+1})
  | _::js, a, s, q, d, x, g, l, v, f =>
    let u := Pulse.shift m s
    let h := Serial.prepare u.1 q d
    let z := ask w k a h.required h.allowed
    let b := subtract x z.1.out.value
    let y := commit h b.1.value.2
    sweepDown w k js z.2 u.2 y.1.value.1 y.1.value.2 b.1.value.1
      (g+z.1.out.gates+b.1.gates+y.1.gates) (l+z.1.reads) (v+z.1.writes)
      (f+(8*m+2+h.patchGates)+h.extra+b.2+y.2)

theorem sweepDown_eq (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1))
    (j p : ℕ) (s : List Bool) (q d : Bus m) (x : Bus (m+1)) (g l v f : ℕ) :
    sweepDown w k (marks j) ⟨marks r,t,b,p⟩ s q d x g l v f =
      (Serial.descend (fixedTest r t b w k) j s q d x g l v f,
       ⟨marks r,t,b,p+j*(5*r+1+3)+1⟩) := by
  induction j generalizing p s q d x g l v f with
  | zero => simp [marks,sweepDown,Serial.descend]
  | succ j ih =>
    simp only [marks_succ j,sweepDown,ask_eq,ih,Serial.descend,step_paid]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.sweepDown_eq
