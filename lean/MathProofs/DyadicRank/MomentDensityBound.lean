import MathProofs.DyadicRank.MomentDensityRun
import MathProofs.DyadicRank.MomentDensityRows

/-! Charge the first writer against the distinct arcs of the
computed first side. Use any eligible witness for the second. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Batch (bits)
open Cache.Slots.Deferred.Direct (arcCount arcCount_le)
open MomentIsland (part)
open MomentScout (score)
open MomentTrial (Colour)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n d p j : ℕ} {N : Input n} {f : Colour n}

theorem at_scale (o : Order (Fin n)) (M : ℕ) (w : Rows n p)
    (hj : j ≤ bits n) (hf : Eligible N (2^j) f) :
    units o N M w ≤ 2*(n+1)+Arena.entries N +
      3*2^j*arcCount (part N (slate N j) false) + score o (part N f true) M w := by
  have h := MomentTrial.tested (MomentTrial.charge o N M w) (slate N) (Nat.lt_succ_of_le hj)
  refine ((Nat.add_le_add_left h (MomentTrial.base N)).trans
    (MomentTrial.charge_le o M w (closed N (2^j)))).trans ?_
  have he := MomentIsland.entries N (side N (2^j))
  have hl : score o (part N (side N (2^j)) false) M w ≤
      3*2^j*arcCount (part N (side N (2^j)) false) :=
    (min_le_left _ _).trans (spent N _)
  have hr := residual_score o M w hf
  simp only [MomentPeel.splitCost,MomentScout.units_eq,slate]
  omega

theorem distinct (N : Input n) (f : Colour n) (b : Bool) :
    arcCount (part N f b) ≤ arcCount N :=
  Finset.sum_le_sum fun a _ => Finset.card_le_card (MomentDuo.targets_le N f b a)

theorem tested (o : Order (Fin n)) (M : ℕ) (w : Rows n p)
    (hj : j ≤ bits n) (hf : Eligible N (2^j) f) :
    units o N M w ≤ 2*(n+1)+Arena.entries N + 3*2^j*arcCount N + score o (part N f true) M w :=
  (at_scale o M w hj hf).trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (distinct _ _ _)) _) _)

theorem raise_limit {t : ℕ} (hf : Eligible N d f) (h : d ≤ t) : Eligible N t f :=
  ⟨hf.1,fun i hi => (hf.2 i hi).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h))⟩

theorem rounded (hd : 1 ≤ d) : 2^bits d ≤ 2*d := by
  have hh : 0 < bits d := by
    by_contra h
    have ha := Batch.lt_two_pow d
    rw [show bits d = 0 by omega,pow_zero] at ha
    omega
  have hb : 2^(bits d-1) ≤ d := by
    by_contra h
    have ha := Batch.bits_le (lt_of_not_ge h)
    omega
  rw [← Nat.sub_add_cancel hh,pow_succ,Nat.mul_comm 2 d]
  exact Nat.mul_le_mul_right _ hb

theorem witness (o : Order (Fin n)) (M : ℕ) (w : Rows n p)
    (hd : 1 ≤ d) (hf : Eligible N d f) :
    units o N M w ≤ 2*(n+1)+Arena.entries N + 6*d*arcCount N + score o (part N f true) M w := by
  by_cases h : d ≤ n
  · have ht := tested o M w (Batch.bits_mono h) (raise_limit hf (Batch.lt_two_pow d).le)
    have he : 3*2^bits d ≤ 6*d := (Nat.mul_le_mul_left 3 (rounded hd)).trans_eq (by ring)
    exact ht.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _) _)
  · have ha := (MomentTail.by_degree N (d := n)
      (fun x => by simpa only [Fintype.card_fin] using Finset.card_le_univ (N x).toFinset)).1
    have hs : score o N M w ≤ arcCount N*n := (MomentScout.walks_le o N M w).trans
      ((MomentPrune.walks_le (MomentPrune.selected N M w) N).trans ha)
    have he := Nat.mul_le_mul_right (arcCount N) (show n ≤ 6*d by omega)
    rw [Nat.mul_comm (arcCount N) n] at hs
    refine (no_loss o N M w).trans ?_
    rw [MomentScout.units_eq]
    omega

end DyadicRank.MomentDensity
