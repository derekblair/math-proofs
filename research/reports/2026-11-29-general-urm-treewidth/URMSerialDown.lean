import URMSerialMasks
import URMPulseRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {m : ℕ}

def downFee (m : ℕ) := 200*m+78

/-- The patch gates belong to the original marker charge. Only
the transfers, moves and tests enter downFee. -/
def descend (p : Test m) :
    ℕ → List Bool → Bus m → Bus m → Bus (m+1) → ℕ → ℕ → ℕ → ℕ → Pulse.Trace (Bus m)
  | 0, s, q, _, _, g, r, w, f => ⟨⟨⟨q,g⟩,r,w⟩,s,[],f⟩
  | k+1, s, q, d, x, g, r, w, f =>
    let u := Pulse.shift m s
    let h := prepare u.1 q d
    let a := p h.required h.allowed
    let b := subtract x a.out.value
    let v := commit h b.1.value.2
    descend p k u.2 v.1.value.1 v.1.value.2 b.1.value.1
      (g+a.out.gates+b.1.gates+v.1.gates) (r+a.reads) (w+a.writes)
      (f+(8*m+2+h.patchGates)+h.extra+b.2+v.2)

def boost {α : Type} (z : Pulse.Trace α) (f : ℕ) : Pulse.Trace α :=
  { z with extra := z.extra+f }

theorem descend_eq (p : Test m) (k : ℕ) (s : List Bool) (q d : Bus m) (x : Bus (m+1))
    (g r w f e : ℕ) :
    descend p k s q d x g r w (f+e) =
      boost (Pulse.descendBits p k s q d x g r w f) (e+k*downFee m) := by
  induction k generalizing s q d x g r w f e with
  | zero => simp only [descend,Pulse.descendBits,boost,zero_mul,add_zero]
  | succ k ih =>
    have price : f+e+(8*m+2+3*m)+(124*m+19)+(48*(m+1)+7)+(28*m+4) =
        f+Pulse.roundFee m+(e+downFee m) := by unfold Pulse.roundFee downFee; omega
    have more : e+downFee m+k*downFee m = e+(k+1)*downFee m := by ring
    simp only [descend,commit_eq,subtract_eq]
    simp only [prepare_eq,price]
    rw [ih,more,Pulse.descendBits]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.descend_eq
