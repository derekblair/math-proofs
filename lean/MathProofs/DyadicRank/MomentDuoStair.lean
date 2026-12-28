import MathProofs.DyadicRank.MomentDuoRank
import MathProofs.DyadicRank.MomentDuoKeep

/-! The incidence term alone can pay for the new coefficient
on the staircase counts. The old solver has a different rate,
so this is a comparison of units, not an elapsed time claim. -/
noncomputable section
namespace DyadicRank.MomentDuo
open MomentLocal (quota)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n e M r t a : ℕ} {N : Input n} {o : Order (Fin n)} {w : Rows n 3}

theorem pay (hn : 1 ≤ n) (ht : 3 ≤ t) (hr : t ≤ r) (he : n*(6*r^3+1) ≤ e)
    (ha : a+5 ≤ (6*t^3+1)*(t-3)) :
    3*n+2+3*e+n*a ≤ e*r := by
  have hd : n*(6*t^3+1) ≤ e :=
    (Nat.mul_le_mul_left n (Nat.add_le_add_right
      (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hr 3)) 1)).trans he
  have hs : n*a+5*n ≤ e*(r-3) := by
    calc
      _ = n*(a+5) := by ring
      _ ≤ n*((6*t^3+1)*(t-3)) := Nat.mul_le_mul_left _ ha
      _ ≤ e*(r-3) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul hd (Nat.sub_le_sub_right hr 3)
  have hx : e*(r-3)+3*e = e*r := by
    rw [Nat.mul_comm 3 e,← Nat.mul_add,Nat.sub_add_cancel (ht.trans hr)]
  omega

theorem stair_units (hn : ∀ x, x ∉ N x) (h : Separate o N 1)
    (hw : ∀ j, small M (w j)) (hv : Live o N w) (hr : 32 ≤ r)
    (he : n*(6*r^3+1) ≤ Arena.entries N) (hd : 2^depth o = n) :
    units o N M w ≤ Arena.entries N*r := by
  have hs := stable hn h M w (unchanged h hw hv)
  have hz : 1 ≤ n := (show 0 < 2^depth o by positivity).trans_eq hd
  rw [hd] at hs
  exact hs.trans (pay hz (by decide : 3 ≤ 32) hr he (by decide))

theorem stair (hn : ∀ x, x ∉ N x) (h : Separate o N 1) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hv : Live o N w) (hr : 32 ≤ r)
    (he : n*(6*r^3+1) ≤ Arena.entries N) (hd : 2^depth o = n) (s : Cells) :
    Priced o N M w s (quota n (Arena.entries N) r 3) :=
  priced hn hm hw (by decide) ((stair_units hn h hw hv hr he hd).trans (Nat.le_add_right _ _)) s

theorem stair_all (hn : ∀ x, x ∉ N x) (h : Separate o N 1) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hr : 1024 ≤ r)
    (he : n*(6*r^3+1) ≤ Arena.entries N) (hd : 2^depth o = n) (s : Cells) :
    Priced o N M w s (Arena.entries N*r) := by
  have hs := separated hn h M w
  have hz : 1 ≤ n := (show 0 < 2^depth o by positivity).trans_eq hd
  rw [hd] at hs
  exact priced hn hm hw (by decide) (hs.trans (pay hz (by decide : 3 ≤ 1024) hr he (by decide))) s

end DyadicRank.MomentDuo
