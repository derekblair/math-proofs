import MathProofs.DyadicRank.StoredNetShift

/-! Use a common upper bound for the final scratch size. Every
instruction in the right summand undergoes one further shift. -/
namespace DyadicRank.StoredNet.Shift
open StoredBuild.Block (move)
variable {n p d : ℕ} {x y : Counted n p}

def Bound (d : ℕ) (x : Counted n p) :=
  ∀ L, x.1.k+1 ≤ L → x.2 ≤ x.1.code.length*(d*rate L)

theorem Bound.more (hx : Bound d x) : Bound (d+1) x := by
  intro L hl
  exact (hx L hl).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))

theorem Bound.negate (hx : Bound d x) : Bound d (negate x) := by
  intro L hl
  change x.1.k+1+1 ≤ L at hl
  have hlen : x.1.code.length ≤ (StoredPad.minus x.1).code.length := by
    simp only [StoredPad.minus,move,List.length_append,List.length_map]
    exact Nat.le_add_right _ _
  exact (hx L (by omega)).trans (Nat.mul_le_mul_right _ hlen)

theorem Bound.add (hx : Bound (d+1) x) (hy : Bound d y) : Bound (d+1) (add x y) := by
  intro L hl
  rw [add_fst] at hl ⊢
  change x.1.k+y.1.k+1+1 ≤ L at hl
  have h : y.1.k+1 ≤ L := by omega
  have hr : rate (y.1.k+1) ≤ rate L :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.clog_mono_right 2 h))
  refine (Nat.add_le_add (Nat.add_le_add (hx L (by omega)) (hy L h))
    (Nat.mul_le_mul_left y.1.code.length hr)).trans ?_
  rw [show x.1.code.length*((d+1)*rate L) + y.1.code.length*(d*rate L) +
    y.1.code.length*rate L = (x.1.code.length+y.1.code.length)*((d+1)*rate L) by ring]
  refine Nat.mul_le_mul_right _ ?_
  simp only [StoredPad.plus,move,List.length_append,List.length_map]
  exact Nat.le_add_right _ _

end DyadicRank.StoredNet.Shift
