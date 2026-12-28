import MathProofs.Erdos151.RamseyEight128Star

/-! Scalar alternatives from the two weight constraints and the
contact inequalities. Retain the parity of the internal mass. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Eight128

set_option maxHeartbeats 1200000 in
theorem cases128 {a z i M N F P K Q : ℕ} (size : z+a = 8) (degree : a ≤ 5+i)
    (one : i ≤ 1) (total : M = N+2*F) (cap : 2*N ≤ z^2) (side : F ≤ z*(2+i))
    (reserve : 6*M ≤ 120+4*Q) (part : K+P = Q) (left : F ≤ K+z*i)
    (right : a*a + 2*F + 2*P ≤ a + 2*z + 2*(a*P))
    (need : 38+4*i ≤ 4*a+M) (budget : 2+5*i+3*Q ≤ 4*a+M)
    (even : ∃ e : ℕ, N = 2*e) (small : K ≤ z*2) :
    (i = 0 ∧ z = 5 ∧ 2*a < F ∧ 2*z ≤ N ∧ 2*K+2*z < 2*F+N+4) ∨
    (i = 0 ∧ z = 4 ∧ a < F ∧ 2*z ≤ N ∧ 2*K+2*z < 2*F+N+4) ∨
    (i = 0 ∧ z = 4 ∧ 6 ≤ N ∧ 8 ≤ F ∧ P ≤ 4) ∨
    (i = 1 ∧ z = 4 ∧ 6 ≤ N ∧ 9 ≤ F ∧ (N = 6 → 10 ≤ F ∧ P ≤ 5)) ∨
    (i = 1 ∧ z = 3 ∧ 4 ≤ N ∧ 9 ≤ F) := by
  obtain ⟨e,eq⟩ := even
  have bound : a ≤ 6 := by omega
  have rem : z = 8-a := by omega
  subst z
  interval_cases i <;> interval_cases a <;> norm_num at * <;> omega

variable {A : SimpleGraph Point} {B Z : Finset Point}

theorem three_star (tf : TriangleFreeOn A univ) (size : Z.card = 3) (five : B.card = 5)
    (dense : 4 ≤ mass A Z) (cap : ∀ z ∈ Z, (neighborsIn A B z).card ≤ 3)
    (many : 9 ≤ links A Z B) : False := by
  obtain ⟨_,u,mu,I,sub,num,contact,split⟩ :=
    star (k := 1) (B := B) tf size dense (by omega)
  have edge := sum_le_sum (s := I) fun z m => adjacent tf (contact z m) B
  have leaves := sum_le_sum (s := I) fun z m => cap z (sub m)
  rw [sum_const,smul_eq_mul,num] at leaves
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,num,five] at edge
  have := cap u mu
  unfold links at split many
  omega

end Erdos151.MarkSums.Eight128
