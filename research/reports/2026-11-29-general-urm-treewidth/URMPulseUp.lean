import URMPulseDown

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
open Routing
variable {m : ℕ}

/-- The next target bit is at the head. Its contribution is
added before the following probe, including on the final round. -/
def ascendBits (p : Test m) :
    ℕ → List Bool → List Bool → Bus m → Bus m → Measured (Bus (m+1)) → ℕ → Trace (Bus (m+1))
  | 0, s, xs, _, _, acc, f => ⟨acc,s,xs,f⟩
  | k+1, s, xs, q, d, acc, f =>
    let u := shift m s
    let e := clearAt u.1 d
    let a := p q e
    let bit := xs.headD false
    let v := update u.1 bit q d e
    let z := offset bit a.out.value acc.out.value
    ascendBits p k u.2 xs.tail v.value.1 v.value.2
      ⟨⟨z.value,acc.out.gates+a.out.gates+v.gates+z.gates⟩,
        acc.reads+a.reads,acc.writes+a.writes⟩ (f+(roundFee m+2))

theorem ascend_eq (p : Test m) (x : Bus m) (es : List (Fin m)) (j : ℕ) (h : Ordered j es)
    (q d : Bus m) (acc : Measured (Bus (m+1))) (f : ℕ) :
    ascendBits p es.length (tape m j) (es.map x) q d acc f =
      ⟨Forward.collect p x es q d acc,tape m (j+es.length),[],f+es.length*(roundFee m+2)⟩ := by
  induction es generalizing j q d acc f with
  | nil => simp [ascendBits,Forward.collect]
  | cons i es ih =>
    rw [Ordered] at h
    have a : j+1+es.length = j+(es.length+1) := by omega
    have b : f+(roundFee m+2)+es.length*(roundFee m+2) =
        f+(es.length+1)*(roundFee m+2) := by ring
    have bit : (x i :: es.map x).headD false = x i := rfl
    simp only [List.length_cons,List.map_cons,List.tail_cons,bit,ascendBits,
      shift_eq i j h.1,clear_hot,update_hot,ih (j+1) h.2,Forward.collect,a,b]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.ascend_eq
