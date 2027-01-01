import MathProofs.DyadicRank.MomentLocalMass

/-! An unchanged branch spends the first term in the maximum.
All proper splits together use the growth from d to d+1. -/
noncomputable section
namespace DyadicRank.MomentLocal
open MomentTrace (extra scale)
variable {V : Type} [DecidableEq V] (N : V → List V)

def total (k d : ℕ) (vs : List V) (a : ℕ) :=
  budget N k d (left vs) a + budget N k d (right vs) a

theorem growth_step (k d a : ℕ) :
    growth k d (a+1) + scale k*growth k d a ≤ growth k (d+1) (a+1) := by
  let x := scale k * (d+1)
  have hx : x ≤ x + scale k := Nat.le_add_right _ _
  calc
    _ = (x+scale k)*x^a := by unfold growth; dsimp only [x]; rw [pow_succ]; ring
    _ ≤ (x+scale k)*(x+scale k)^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx a)
    _ = _ := by
      rw [growth,Nat.mul_succ (scale k) (d+1),pow_succ _ a,Nat.mul_comm]

theorem budget_step (k d : ℕ) (vs : List V) (a : ℕ) :
    total N k d vs (a+1) + scale k * (letters N vs ^ extra a * total N k d vs a) ≤
      budget N k (d+1) vs (a+1) := by
  let both := fun j => mass N d (left vs) j + mass N d (right vs) j
  let z := mass N (d+1) vs (a+1)
  have h₁ : both (a+1) ≤ z := by
    dsimp only [z]
    rw [mass]
    exact le_max_left _ _
  have h₂ : letters N vs ^ extra a * both a ≤ z := by
    dsimp only [z]
    rw [mass,Nat.add_sub_cancel]
    exact le_max_right _ _
  have he (j : ℕ) : total N k d vs j = both j * growth k d j :=
    (Nat.add_mul _ _ _).symm
  rw [he,he,← Nat.mul_assoc (letters N vs ^ extra a)]
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ h₁)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₂))).trans ?_
  rw [Nat.mul_left_comm (scale k) z,← Nat.mul_add]
  exact Nat.mul_le_mul_left z (growth_step k d a)

end DyadicRank.MomentLocal
