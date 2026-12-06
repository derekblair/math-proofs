import Std.Tactic

namespace TiltedOdds

theorem pair_factor (d u v : Nat) :
    (d+u+1)*(d+v+1) = (d+1)*(d+u+v+1)+u*v := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm u d]
  omega

theorem pair_cov (a b c d : Nat) (hab : a≤b) (hcd : c≤d) :
    a*d+b*c ≤ a*c+b*d := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hcd
  rw [hr, hs]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

structure Row where
  w : Nat
  f : Nat
  g : Nat

def W : List Row → Nat
  | [] => 0
  | x::xs => x.w + W xs
def F : List Row → Nat
  | [] => 0
  | x::xs => x.w*x.f + F xs
def G : List Row → Nat
  | [] => 0
  | x::xs => x.w*x.g + G xs
def H : List Row → Nat
  | [] => 0
  | x::xs => x.w*(x.f*x.g) + H xs

theorem cross_sum (a : Row) (xs : List Row)
    (hm : ∀ b, b∈xs → a.f≤b.f ∧ a.g≤b.g) :
    a.f*G xs + a.g*F xs ≤ H xs + (a.f*a.g)*W xs := by
  induction xs with
  | nil => simp [W,F,G,H]
  | cons b bs ih =>
    have h := hm b (by simp)
    have p := pair_cov a.f b.f a.g b.g h.1 h.2
    have pp := Nat.mul_le_mul_left b.w p
    have tail := ih (fun c hc => hm c (by simp [hc]))
    simp only [Nat.mul_add] at pp
    simp only [W,F,G,H,Nat.mul_add]
    have m1 : a.f * (b.w*b.g) = b.w*(a.f*b.g) := by ac_rfl
    have m2 : a.g * (b.w*b.f) = b.w*(b.f*a.g) := by ac_rfl
    have m3 : a.f*a.g*b.w=b.w*(a.f*a.g) := by ac_rfl
    rw [m1,m2,m3]
    omega

def Ordered : List Row → Prop
  | [] => True
  | a::xs => (∀ b, b∈xs → a.f≤b.f ∧ a.g≤b.g) ∧ Ordered xs

theorem finite_chebyshev (xs : List Row) (ho : Ordered xs) :
    F xs * G xs ≤ W xs * H xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have hmono := (show (∀ b, b∈xs → a.f≤b.f ∧ a.g≤b.g) ∧ Ordered xs from ho)
    have htail := ih hmono.2
    have hcross := Nat.mul_le_mul_left a.w (cross_sum a xs hmono.1)
    simp only [Nat.mul_add] at hcross
    simp only [F,G,W,H,Nat.add_mul,Nat.mul_add]
    have p1 : a.w*a.f*(a.w*a.g) = a.w*(a.w*(a.f*a.g)) := by ac_rfl
    have p2 : a.w*a.f*G xs = a.w*(a.f*G xs) := by ac_rfl
    have p3 : F xs*(a.w*a.g) = a.w*(a.g*F xs) := by ac_rfl
    have p4 : W xs*(a.w*(a.f*a.g))=a.w*(a.f*a.g*W xs) := by ac_rfl
    rw [p1,p2,p3,p4]
    omega

theorem cutoff257 (n p q b c z : Nat) (hn : 0<n)
    (hp : 1000*p≤257*n) (hq : q≤p)
    (hb : 2*n < 3*(p+q+b)) (hc : 2*n < 3*(p+q+c))
    (hs : p+q+b+c+z=n) (hOdds : 2*b*c≤q*z) : False := by
  have B : 458*n≤3000*b := by omega
  have C : 458*n≤3000*c := by omega
  have Q : 3000*q≤771*n := by omega
  have Z : 3000*z≤542*n := by omega
  have lo := Nat.mul_le_mul B C
  have hi := Nat.mul_le_mul Q Z
  have mid := Nat.mul_le_mul_left (3000*3000) hOdds
  have e1 : (3000*3000)*(2*b*c)=2*((3000*b)*(3000*c)) := by ac_rfl
  have e2 : (3000*3000)*(q*z)=(3000*q)*(3000*z) := by ac_rfl
  rw [e1,e2] at mid
  have all := Nat.le_trans (Nat.mul_le_mul_left 2 lo) (Nat.le_trans mid hi)
  have a1 : 2*((458*n)*(458*n))=(2*458*458)*(n*n) := by ac_rfl
  have a2 : (771*n)*(542*n)=(771*542)*(n*n) := by ac_rfl
  rw [a1,a2] at all
  change 419528*(n*n)≤417882*(n*n) at all
  have pos := Nat.mul_pos hn hn
  omega

#print axioms pair_factor
#print axioms pair_cov
#print axioms cross_sum
#print axioms finite_chebyshev
#print axioms cutoff257
end TiltedOdds
