import MathProofs.DyadicRank.MomentFiveFloor

/-! Numerical separation for the staircase example. The incidence
estimate and the formula counts are hypotheses about the input.
No lower bound for arbitrary profile algorithms is asserted. -/
noncomputable section
namespace DyadicRank.MomentFive
open MomentLocal (quota reduced root)
open MomentResident (space)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n e r M : ℕ}

theorem separation (hr : 8 ≤ r) (he : e ≤ n*(6*r^3+1)) (hn : 1 ≤ n) :
    r*quota n e r 3 ≤ 7*n*r^5 := by
  have hp : 1 ≤ r := by omega
  have hx := Nat.mul_le_mul_left n (Nat.pow_le_pow_right hp (by decide : 2 ≤ 4))
  have hy : 8*(n*r^4) ≤ n*r^5 :=
    (Nat.mul_le_mul_right (n*r^4) hr).trans_eq (by ring)
  calc
    _ ≤ r*(n*(6*r^3+1)*r + 2*n*r^3) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ he)
        (Nat.mul_le_mul (by omega) (MomentObstruction.scale_le hp 3)))
    _ = 6*(n*r^5) + n*r^2 + 2*(n*r^4) := by ring
    _ ≤ 7*(n*r^5) := by omega
    _ = _ := by ring

theorem gap (o : Order (Fin n)) (N : Input n) {w : Rows n 3}
    (hw : ∀ j, small M (w j)) (hn : 1 ≤ n) (hr : 8 ≤ r)
    (he : Arena.entries N ≤ n*(6*r^3+1))
    (hi : n*r^6 ≤ records N) (hl : 16*n*r^5 ≤ root o (reduced N M w) 3)
    (ha : root o (reduced N M w) 3 < walks (reduced N M w))
    (hb : root o (reduced N M w) 3 < (MomentFusion.plan N).volume)
    (hu : root o (reduced N M w) 3 < (MomentRediscover.panel (reduced N M w)).volume) :
    (∀ s : Cells, space o (reduced N M w) 3 ≤ s.length →
      r*quota n (Arena.entries N) r 3 < (run o N M w s).2) ∧
    (root o (reduced N M w) 3 < records N →
      r*quota n (Arena.entries N) r 3 < request o N M w) := by
  have hx : r*quota n (Arena.entries N) r 3 < 8*(n*r^5) := by
    refine (separation hr he hn).trans_lt ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos hn (pow_pos (by omega) _))
  have hy : 8*(n*r^5) ≤ n*r^6 :=
    (Nat.mul_le_mul_right (n*r^5) hr).trans_eq (by ring)
  have hz : 8*(n*r^5) ≤ root o (reduced N M w) 3 := by
    rw [Nat.mul_assoc] at hl
    omega
  constructor
  · intro s hs
    exact hx.trans_le ((le_min (hy.trans hi) hz).trans (floor o N hw ha hb hu s hs))
  · intro ht
    have hd := forced o N hw ha hb hu ht
    omega

end DyadicRank.MomentFive
