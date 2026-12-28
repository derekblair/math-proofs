import MathProofs.DyadicRank.MomentPruneScan
import MathProofs.DyadicRank.MomentWidthSurvey

/-! Charge the existing distinct-degree survey and each signed
weight probe once. The mask allowance includes two degree reads,
four threshold comparisons, Boolean gates and three flag writes. -/
noncomputable section
namespace DyadicRank.MomentPrune
open Batch (bits)
open Cache.Slots (transfer)
open Cache.Slots.Deferred.Direct
open MomentWidth (survey survey_bound port)
open Route Sieve Sieve.Pinned
variable {n p M : ℕ}

def maskPrice (h p : ℕ) :=
  2*transfer h h + 4*(h+bits p+1) + p+6 + 3*transfer h 1

def build (N : Input n) (M : ℕ) (w : Rows n p) : Input n × ℕ :=
  let d := surveyPins N
  let c := probeBill (port (bits n) p) M w
  let t := pass (masks d.1 M w) N
  (t.1,d.2+c+n*maskPrice (bits n) p+t.2)

def buildPrice (n e h u p : ℕ) :=
  survey n e h + ((2+p)*n*(transfer (port h p) (u+1)+u+1)+1) +
    n*maskPrice h p + scanPrice n e e h

def selected (N : Input n) (M : ℕ) (w : Rows n p) := masks (pinDegrees N) M w

theorem build_spec (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j)) :
    (build N M w).1 = prune (selected N M w) N ∧
    (build N M w).2 ≤ buildPrice n (Arena.entries N) (bits n) (bits M) p := by
  let s := selected N M w
  have hd := (surveyPins_le N).trans (survey_bound n (Arena.entries N))
  obtain ⟨ha,hc⟩ := pass_spec s N
  have ht : scanPrice n (Arena.entries N) (Arena.entries (prune s N)) (bits n) ≤
      scanPrice n (Arena.entries N) (Arena.entries N) (bits n) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (entries_le s N)) _
  dsimp only [build]
  rw [(surveyPins_spec N).1,probeBill_eq _ hw]
  exact ⟨ha,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right hd _) _) (hc.le.trans ht)⟩

end DyadicRank.MomentPrune
