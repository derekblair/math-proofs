import Lean

namespace BalancedNine.M25Saturated
def pal (x : Int) : Prop :=
  x = 6 ∨ x = -2 ∨ x = -10 ∨ x = -18 ∨
  x = -6 ∨ x = 2 ∨ x = 10 ∨ x = 18

theorem positive16 (t : Int) (h : pal (16-3*t)) : 32 ≤ 16*t ∧ (16*t=32 → t=2) := by
  unfold pal at h
  omega

theorem positive24 (t : Int) (h : pal (24-3*t)) : 48 ≤ 24*t ∧ (24*t=48 → t=2) := by
  unfold pal at h
  omega

theorem positive40 (t : Int) (h : pal (40-3*t)) : 400 ≤ 40*t ∧ (40*t=400 → t=10) := by
  unfold pal at h
  omega

theorem saturation (k q u v w : Int) (kmax : k ≤ 18) (qmin : 0 ≤ q)
    (hu : 4*32 ≤ u) (hv : 12*48 ≤ v) (hw : 4*400 ≤ w)
    (hh : u+v+w = 128*(k-q)) :
    k=18 ∧ q=0 ∧ u=128 ∧ v=576 ∧ w=1600 := by omega

theorem zeroFibreImpossible (a b c : Int)
    (h0 : 16+a+b+c=0) (h4 : -16+a+b-c=0)
    (h8 : 16-a+b-c=0) (h16 : 16+a-b-c=0) : False := by omega

#print axioms positive16
#print axioms positive24
#print axioms positive40
#print axioms saturation
#print axioms zeroFibreImpossible
end BalancedNine.M25Saturated
