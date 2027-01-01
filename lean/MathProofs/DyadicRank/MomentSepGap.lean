import MathProofs.DyadicRank.MomentSepStair
import MathProofs.DyadicRank.MomentJointGap

/-! Compare the winning coefficient with the demand of the
one-vertex algorithm. This compares counts before the new rate. -/
noncomputable section
namespace DyadicRank.MomentSep
open MomentLocal (root reduced)
open MomentTwin (Undirected)
open Route (Input)
open Sieve Sieve.Pinned
variable {n M r : ℕ} {N : Input n} {f : Flag n} {o : Order (Fin n)} {w : Rows n 3}

theorem old_score (hl : MomentDuo.Large o N M w r) :
    MomentScout.score o N M w = root o (reduced N M w) 3 := by
  obtain ⟨_,ha,hb,hc,hi⟩ := hl
  rw [MomentScout.score,MomentFive.previous,MomentChoice.jobs,min_eq_right ha.le,
    min_eq_right hb.le,min_eq_right hc.le,min_eq_right hi.le]

theorem bypass (hu : Undirected N) (hn : ∀ x, x ∉ N x) (h : Stair o N f r)
    (hw : ∀ j, small M (w j)) (ht : MomentJoint.Two N) (he : Arena.entries N ≤ 8*n*r^3)
    (hl : MomentDuo.Large o N M w r) :
    winner o N (hubs N) M w = seven o N (hubs N) f M w ∧
      r^2*(seven o N (hubs N) f M w).units < 2*MomentJoint.demand o N M w := by
  obtain ⟨hf,hz⟩ := staircase hu hn h M w
  have hx : r^2*(seven o N (hubs N) f M w).units ≤ 4*root o (reduced N M w) 3 := by
    refine (Nat.mul_le_mul_left _ (hz.trans (Nat.mul_le_mul_left 8 he))).trans ?_
    exact (show r^2*(8*(8*n*r^3)) = 4*(16*n*r^5) by ring).le.trans
      (Nat.mul_le_mul_left 4 hl.1)
  have ha := h.large
  have hr : 4 ≤ r^2 := (show 4 ≤ (2^27:ℕ)^2 by decide).trans (Nat.pow_le_pow_left ha _)
  have hy := (Nat.mul_le_mul_right (seven o N (hubs N) f M w).units hr).trans hx
  have hb : (seven o N (hubs N) f M w).units < MomentFive.units o N M w := by
    rw [MomentScout.units_eq,old_score hl]
    omega
  constructor
  · change (seven o N (hubs N) f M w).units < (call o N M w).units at hb
    rw [winner,hf,best,pick,ite_eq_left hb]
  · rw [(MomentJoint.unchanged hn ht o M w).2]
    obtain ⟨_,ha',hb',hc',hi'⟩ := hl
    have ht' := MomentFive.forced o N hw ha' hb' hc' hi'
    omega

end DyadicRank.MomentSep
