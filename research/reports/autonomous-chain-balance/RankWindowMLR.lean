import Lean
namespace RankWindowMLR

theorem adjacent_cross (At Bt An Bn RA RB : Nat)
    (ha : 0 < RA) (hb : 0 < RB)
    (hR : RB*At ≤ RA*Bt) (hL : RA*Bn ≤ RB*An) :
    At*Bn ≤ An*Bt := by
  have h := Nat.mul_le_mul hR hL
  have h' : (RA*RB)*(At*Bn) ≤ (RA*RB)*(An*Bt) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  exact Nat.le_of_mul_le_mul_left h' (Nat.mul_pos ha hb)

theorem cross_compose (A B C D E F : Nat)
    (hC : 0 < C) (hD : 0 < D)
    (h1 : A*D ≤ C*B) (h2 : C*F ≤ E*D) :
    A*F ≤ E*B := by
  have h := Nat.mul_le_mul h1 h2
  have h' : (C*D)*(A*F) ≤ (C*D)*(E*B) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  exact Nat.le_of_mul_le_mul_left h' (Nat.mul_pos hC hD)

theorem right_bad_pinned (a b t : Int) (ha : a=t+1) (h : b ≤ a) (hb : t < b) :
    b=t+1 := by omega

theorem left_bad_pinned (a b t : Int) (hb : b=t) (h : b ≤ a) (ha : a<t+1) :
    a=t := by omega

theorem marker_cut_shift (p a : Int) : p<a ↔ p+1<a+1 := by omega

#print axioms adjacent_cross
#print axioms cross_compose
#print axioms right_bad_pinned
#print axioms left_bad_pinned
#print axioms marker_cut_shift
end RankWindowMLR
