import URMPulseMask

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
open Routing
variable {m : ℕ}

structure Trace (α : Type) where
  result : Measured α
  marks : List Bool
  target : List Bool
  extra : ℕ

/-- Read, save and rewind the m marker positions, then push
false. Two gates clear a mask bit and one sets it. -/
def roundFee (m : ℕ) := 8*m+2+3*m

def descendBits (p : Test m) :
    ℕ → List Bool → Bus m → Bus m → Bus (m+1) → ℕ → ℕ → ℕ → ℕ → Trace (Bus m)
  | 0, s, q, _, _, g, r, w, f => ⟨⟨⟨q,g⟩,r,w⟩,s,[],f⟩
  | k+1, s, q, d, x, g, r, w, f =>
    let u := shift m s
    let e := clearAt u.1 d
    let a := p q e
    let b := balance x a.out.value
    let v := update u.1 b.value.2 q d e
    descendBits p k u.2 v.value.1 v.value.2 b.value.1
      (g+a.out.gates+b.gates+v.gates) (r+a.reads) (w+a.writes) (f+roundFee m)

theorem descend_eq (p : Test m) (es : List (Fin m)) (j : ℕ) (h : Ordered j es)
    (q d : Bus m) (x : Bus (m+1)) (g r w f : ℕ) :
    descendBits p es.length (tape m j) q d x g r w f =
      ⟨Forward.follow p es q d x g r w,tape m (j+es.length),[],f+es.length*roundFee m⟩ := by
  induction es generalizing j q d x g r w f with
  | nil => simp [descendBits,Forward.follow]
  | cons i es ih =>
    rw [Ordered] at h
    have a : j+1+es.length = j+(es.length+1) := by omega
    have b : f+roundFee m+es.length*roundFee m = f+(es.length+1)*roundFee m := by ring
    simp only [List.length_cons,descendBits,shift_eq i j h.1,clear_hot,update_hot,
      ih (j+1) h.2,Forward.follow,a,b]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.descend_eq
