import URMRibbonRetire

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

def sweepUp (w : Bus (n+1)) (k : Bus (m+1)) :
    List Bool → Supply → List Bool → List Bool → Bus m → Bus m →
      Measured (Bus (m+1)) → ℕ → Pulse.Trace (Bus (m+1)) × Supply
  | [], a, s, xs, _, _, acc, f =>
    (⟨acc,s,xs,f⟩,a)
  | _::js, a, s, xs, q, d, acc, f =>
    let u := move m s a
    let h := Serial.prepare u.bits q d
    let z := ask w k u.supply h.required h.allowed
    let bit := xs.headD false
    let y := commit h bit
    let v := addOffset bit z.test.out.value acc.out.value
    sweepUp w k js z.next u.tape xs.tail y.1.value.1 y.1.value.2
      ⟨⟨v.1.value,acc.out.gates+z.test.out.gates+y.1.gates+v.1.gates⟩,
        acc.reads+z.test.reads,acc.writes+z.test.writes⟩
      (f+(8*m+2+h.patchGates+2)+h.extra+v.2+y.2)

theorem sweepUp_eq (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1))
    (j p : ℕ) (s xs : List Bool) (q d : Bus m) (acc : Measured (Bus (m+1))) (f : ℕ) :
    sweepUp w k (marks j) (ready n m r t b p) s xs q d acc f =
      (Serial.ascend (query n m r t b w k) j s xs q d acc f,
       ready n m r t b (p+j*probeReserve n m r)) := by
  induction j generalizing p s xs q d acc f with
  | zero => simp [marks,sweepUp,Serial.ascend]
  | succ j ih =>
    simp only [marks_succ j,sweepUp,move_eq,ask_eq,ih,Serial.ascend,pay_step]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.sweepUp_eq
