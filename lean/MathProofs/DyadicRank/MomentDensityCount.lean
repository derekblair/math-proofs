import MathProofs.DyadicRank.MomentDensity
import MathProofs.DyadicRank.MomentPeelRankCounts

/-! Regroup by the names in the original input. The estimate for
the first call uses only the entries actually sent to that call. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Finset
open Cache.Slots.Deferred.Direct (arcCount)
open MomentDuo (batchSize)
open MomentIsland (part Closed)
open MomentLink (name)
open MomentScatter (total)
open MomentTrial (Colour)
open Route (Input)
variable {n : ℕ} {N : Input n} {f : Colour n} {d : ℕ}

theorem group (N : Input n) (u : Colour n) (v : Fin n → ℕ) :
    (∑ x, if u (name N x) = false then v x else 0) =
      ∑ i, if u i = false then total (name N) v i else 0 := by
  rw [← MomentScatter.sum_total (name N) (fun x => if u (name N x) = false then v x else 0)]
  refine sum_congr rfl fun i _ => ?_
  unfold total
  by_cases h : u i = false
  · rw [ite_eq_left h]
    refine sum_congr rfl fun x hx => ?_
    change (if u (name N x) = false then v x else 0) = v x
    rw [(mem_filter.mp hx).2,ite_eq_left h]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun x hx => ?_
    rw [(mem_filter.mp hx).2,ite_eq_right h]

theorem spent (N : Input n) (d : ℕ) :
    MomentFive.records (part N (side N d) false) ≤ 3*d*arcCount (part N (side N d) false) := by
  let f := side N d
  have ha : arcCount (part N f false) = ∑ x, if f x = false then degree N x else 0 := by
    refine sum_congr rfl fun x _ => ?_
    by_cases h : f x = false <;> simp [degree,part,h]
  have ht : MomentFive.records (part N f false) ≤
      ∑ x, if f x = false then batchSize N x else 0 := by
    change (∑ x, batchSize (part N f false) x) ≤ _
    exact sum_le_sum fun x _ => MomentDuo.batch_le (closed N d) false x
  refine ht.trans ?_
  rw [ha]
  unfold f side
  rw [group,group,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases h : cutOff N d i = false
  · rw [ite_eq_left h,ite_eq_left h]
    exact le_of_not_gt (fun he => Bool.false_ne_true (h.symm.trans (decide_eq_true he)))
  · simp only [ite_eq_right h,Nat.mul_zero,le_refl]

theorem residual_score (o : Order (Fin n)) (M : ℕ) {p : ℕ} (w : Sieve.Pinned.Rows n p)
    (hf : Eligible N d f) :
    MomentScout.score o (part N (side N d) true) M w ≤ MomentScout.score o (part N f true) M w := by
  have hs := MomentPeel.residual_slack o M w (closed N d) (contains hf)
  simp only [MomentScout.units_eq] at hs
  omega

end DyadicRank.MomentDensity
