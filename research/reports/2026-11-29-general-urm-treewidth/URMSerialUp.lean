import URMSerialDown

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {m : ℕ}

def upFee (m : ℕ) := 170*m+43

def ascend (p : Test m) :
    ℕ → List Bool → List Bool → Bus m → Bus m → Measured (Bus (m+1)) → ℕ →
    Pulse.Trace (Bus (m+1))
  | 0, s, xs, _, _, acc, f => ⟨acc,s,xs,f⟩
  | k+1, s, xs, q, d, acc, f =>
    let u := Pulse.shift m s
    let h := prepare u.1 q d
    let a := p h.required h.allowed
    let bit := xs.headD false
    let v := commit h bit
    let z := addOffset bit a.out.value acc.out.value
    ascend p k u.2 xs.tail v.1.value.1 v.1.value.2
      ⟨⟨z.1.value,acc.out.gates+a.out.gates+v.1.gates+z.1.gates⟩,
        acc.reads+a.reads,acc.writes+a.writes⟩
      (f+(8*m+2+h.patchGates+2)+h.extra+z.2+v.2)

theorem ascend_eq (p : Test m) (k : ℕ) (s xs : List Bool) (q d : Bus m)
    (acc : Measured (Bus (m+1))) (f e : ℕ) :
    ascend p k s xs q d acc (f+e) =
      boost (Pulse.ascendBits p k s xs q d acc f) (e+k*upFee m) := by
  induction k generalizing s xs q d acc f e with
  | zero => simp only [ascend,Pulse.ascendBits,boost,zero_mul,add_zero]
  | succ k ih =>
    have price : f+e+(8*m+2+3*m+2)+(124*m+19)+(18*(m+1)+2)+(28*m+4) =
        f+(Pulse.roundFee m+2)+(e+upFee m) := by unfold Pulse.roundFee upFee; omega
    have more : e+upFee m+k*upFee m = e+(k+1)*upFee m := by ring
    simp only [ascend,commit_eq,addOffset_eq]
    simp only [prepare_eq,price]
    rw [ih,more,Pulse.ascendBits]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.ascend_eq
