import Std.Tactic

namespace OrientedHeadCutoff

theorem cutoffFourFifteenths (n p q b c z : Nat) (hn : 0<n)
    (hp : 15*p≤4*n) (hq : q≤p)
    (hb : 2*n < 3*(p+q+b)) (hc : 2*n < 3*(p+q+c))
    (hs : p+q+b+c+z=n) (hOdds : 3*b*c≤q*z) : False := by
  have B : 2*n<15*b := by omega
  have C : 2*n<15*c := by omega
  have Q : 15*q≤4*n := by omega
  have Z : 15*z≤3*n := by omega
  have lo₁ := Nat.mul_lt_mul_of_pos_right B (by omega : 0<2*n)
  have lo₂ := Nat.mul_le_mul_left (15*b) (Nat.le_of_lt C)
  have lo := Nat.lt_of_lt_of_le lo₁ lo₂
  have hi := Nat.mul_le_mul Q Z
  have mid := Nat.mul_le_mul_left (15*15) hOdds
  have e1 : (15*15)*(3*b*c)=3*((15*b)*(15*c)) := by ac_rfl
  have e2 : (15*15)*(q*z)=(15*q)*(15*z) := by ac_rfl
  rw [e1,e2] at mid
  have low := Nat.mul_lt_mul_of_pos_left lo (by decide : 0<3)
  have all := Nat.lt_of_lt_of_le low (Nat.le_trans mid hi)
  have h1 : 3*((2*n)*(2*n))=(3*2*2)*(n*n) := by ac_rfl
  have h2 : (4*n)*(3*n)=(4*3)*(n*n) := by ac_rfl
  rw [h1,h2] at all
  exact Nat.lt_irrefl _ all

theorem combine_oriented (q d e u v uk vk : Nat)
    (h₁ : uk*v≤q*d) (h₂ : u*vk≤q*e) :
    uk*v+u*vk≤q*(d+e) := by
  rw [Nat.mul_add]
  omega

#print axioms cutoffFourFifteenths
#print axioms combine_oriented
end OrientedHeadCutoff
