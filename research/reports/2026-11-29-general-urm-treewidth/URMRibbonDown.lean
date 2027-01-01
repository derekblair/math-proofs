import URMRibbonRetire

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

def sweepDown (w : Bus (n+1)) (k : Bus (m+1)) :
    List Bool → Supply → List Bool → Bus m → Bus m → Bus (m+1) → ℕ → ℕ → ℕ → ℕ →
      Pulse.Trace (Bus m) × Supply
  | [], a, s, q, _, _, g, l, v, f =>
    (⟨⟨⟨q,g⟩,l,v⟩,s,[],f⟩,a)
  | _::js, a, s, q, d, x, g, l, v, f =>
    let u := move m s a
    let h := Serial.prepare u.bits q d
    let z := ask w k u.supply h.required h.allowed
    let b := subtract x z.test.out.value
    let y := commit h b.1.value.2
    sweepDown w k js z.next u.tape y.1.value.1 y.1.value.2 b.1.value.1
      (g+z.test.out.gates+b.1.gates+y.1.gates) (l+z.test.reads) (v+z.test.writes)
      (f+(8*m+2+h.patchGates)+h.extra+b.2+y.2)

theorem sweepDown_eq (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1))
    (j p : ℕ) (s : List Bool) (q d : Bus m) (x : Bus (m+1)) (g l v f : ℕ) :
    sweepDown w k (marks j) (ready n m r t b p) s q d x g l v f =
      (Serial.descend (query n m r t b w k) j s q d x g l v f,
       ready n m r t b (p+j*probeReserve n m r)) := by
  induction j generalizing p s q d x g l v f with
  | zero => simp [marks,sweepDown,Serial.descend]
  | succ j ih =>
    simp only [marks_succ j,sweepDown,move_eq,ask_eq,ih,Serial.descend,pay_step]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.sweepDown_eq
