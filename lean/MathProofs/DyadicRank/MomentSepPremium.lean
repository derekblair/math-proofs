import MathProofs.DyadicRank.MomentSepCover
import MathProofs.DyadicRank.MomentSepAuto

/-! The winning price already includes the original raw input.
Isolate exactly how much the seven scores have to save. -/
noncomputable section
namespace DyadicRank.MomentSep
open MomentScout (score)
open MomentTrial (base)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p : ℕ} {N : Input n} {S : Finset (Fin n)} {f : Flag n}

def scores (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (f : Flag n)
    (M : ℕ) (w : Rows n p) :=
  let a := fun b => outer S f b
  let h := hub S
  let t := fun b => score o (side N S f b) M (box w h (a b)) +
    score o (side N S f b) M (box w (a b) (inner S f b)) +
    score o (star N S) M (box w (a b) (a (!b)))
  score o (star N S) M (box w h h) + t false + t true

theorem seven_units (hc : Closed N S f) (o : Order (Fin n)) (M : ℕ) (w : Rows n p) :
    (seven o N S f M w).units = base N + (repeats N S + scores o N S f M w) := by
  have h := seven_base hc
  simp only [seven,central,lateral,join,call,MomentScout.units_eq,scores,base,
    show (!false) = true by rfl,show (!true) = false by rfl]
  omega

theorem price_iff (hc : Closed N S f) (o : Order (Fin n)) (M : ℕ) (w : Rows n p) :
    (seven o N S f M w).units < (call o N M w).units ↔
      repeats N S + scores o N S f M w < score o N M w := by
  rw [seven_units hc]
  change base N + (repeats N S + scores o N S f M w) < base N + score o N M w ↔ _
  omega

theorem exact_min (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n))
    (M : ℕ) (w : Rows n p) :
    coefficient o N S M w = min (MomentFive.units o N M w) (seven o N S (colour N S) M w).units := by
  rw [coefficient,winner,best,pick_units]
  have h : base N ≤ (seven o N S (colour N S) M w).units := by
    rw [seven_units (closed N S)]
    exact Nat.le_add_right _ _
  exact max_eq_right (le_min (Nat.le_add_right _ _) h)

theorem keep (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (M : ℕ) (w : Rows n p)
    (hs : score o N M w ≤ repeats N S) :
    winner o N S M w = call o N M w := by
  have he := hs.trans (Nat.le_add_right _ (scores o N S (colour N S) M w))
  have h := mt (price_iff (closed N S) o M w).mp (not_lt.mpr he)
  rw [winner,best,pick,ite_eq_right h]

end DyadicRank.MomentSep
