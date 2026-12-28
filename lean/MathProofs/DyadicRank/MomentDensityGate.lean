import MathProofs.DyadicRank.MomentDensitySelect
import MathProofs.DyadicRank.MomentPeelRoute

/-! Request only the selected workspace. On equal coefficients
the first trial leaves the original admission test unchanged. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Batch (bits)
open MomentDuo (capacity)
open MomentIsland (part)
open MomentPeel (both)
open MomentTrial (base)
open MomentWire (answerBits seedBits)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p : ℕ}

def pick (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) := (winner o N M w).1
def units (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  base N + (winner o N M w).2

def request (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  let f := pick o N M w
  if both N f then
    capacity (MomentFive.request o (part N f false) M w) (MomentFive.request o (part N f true) M w)
      (answerBits n M p)
  else MomentFive.request o N M w

def boundary (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  let f := pick o N M w
  if both N f then
    MomentSplice.edge (MomentFive.boundary o (part N f false) M w)
      (MomentFive.boundary o (part N f true) M w) (answerBits n M p)
  else MomentFive.boundary o N M w

theorem reach (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    let Y := answerBits n M p
    let S := seedBits n M p
    request o N M w = max (max (boundary o N M w) Y)
      (if both N (pick o N M w) then Y+S else S) := by
  simp only [request,boundary,MomentDuo.five_request,capacity,MomentSplice.edge,MomentWire.port]
  split_ifs <;> omega

theorem span_le (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    max (boundary o N M w) (answerBits n M p) ≤ request o N M w := by
  rw [reach]
  exact le_max_left _ _

theorem units_eq (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    units o N M w = if both N (pick o N M w) then MomentPeel.splitCost o N M w (pick o N M w)
      else MomentFive.units o N M w := by
  rw [units,winner,MomentTrial.actual,MomentTrial.charge_eq] <;> rfl

theorem no_loss (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    units o N M w ≤ MomentFive.units o N M w := by
  have h := MomentTrial.baseline (MomentTrial.charge o N M w) (slate N) (bits n+1)
  rw [MomentTrial.single] at h
  exact Nat.add_le_add_left h (base N)

theorem tie (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (h : MomentFive.units o N M w ≤ units o N M w) :
    pick o N M w = (fun _ => false) ∧ request o N M w = MomentFive.request o N M w := by
  have ha : pick o N M w = (fun _ => false) := by
    unfold pick winner
    apply MomentTrial.ties
    rw [MomentTrial.single]
    change base N + MomentScout.score o N M w ≤ base N + (winner o N M w).2 at h
    exact Nat.le_of_add_le_add_left h
  have he : ¬ both N (pick o N M w) = true := by
    rw [ha]
    intro ht
    obtain ⟨_,hx,_⟩ := (MomentPeel.live_iff _ _ _).mp ((MomentPeel.both_iff _ _).mp ht).2.2
    cases hx
  exact ⟨ha,by simp only [request,ite_eq_right he]⟩

end DyadicRank.MomentDensity
