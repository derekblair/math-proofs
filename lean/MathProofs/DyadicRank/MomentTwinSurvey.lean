import MathProofs.DyadicRank.MomentTwinDiagonal
import MathProofs.DyadicRank.MomentPruneOutput

/-! Select a solver without forming the walks. Count the walks of the
filtered host, but test the representatives on the original host with
its chosen diagonal. Count two separate panels for the latter test. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache.Slots (transfer)
open Cache.Slots.Deferred.Direct
open MomentPrune (prune entries_le)
open MomentWidth (survey survey_bound)
open Route (Input)
open Sieve.Pinned
variable {n : ℕ}

def walkCount (d : PinDegrees n) := ∑ x, d.inCount x * d.outCount x

theorem counted (N : Input n) : walkCount (surveyPins N).1 = walks N := by
  rw [(surveyPins_spec N).1]
  rfl

def Maps.choose (C : Maps n) (B U : Input n) :=
  C.test B (surveyPins B).1 (Discovery.prepare B).1 &&
    decide (C.volume ≤ walkCount (surveyPins U).1)

theorem Maps.choose_iff (C : Maps n) (B U : Input n) :
    C.choose B U = true ↔ C.Valid B ∧ C.volume ≤ walks U := by
  rw [Maps.choose,Bool.and_eq_true,C.test_iff,counted,decide_eq_true_eq]

def checkArc (h : ℕ) := 2*transfer h h + 4*(h+1) + h+4

def checkRow (h : ℕ) :=
  12*transfer h h + 2*(3*(h+1)+1) + 2*h + 2*(3*h+3)^2 + 12

def selectFee (B U : Input n) :=
  (surveyPins U).2 + (surveyPins B).2 + (Discovery.prepare B).2 +
    Arena.entries B*checkArc (bits n) + (n+1)*checkRow (bits n)

def selectPrice (n e h : ℕ) :=
  survey n e h + survey n (e+n) h + survey n (e+n) h +
    (e+n)*checkArc h + (n+1)*checkRow h

theorem survey_le {N : Input n} {e : ℕ} (he : Arena.entries N ≤ e) :
    (surveyPins N).2 ≤ survey n e (bits n) := by
  refine ((surveyPins_le N).trans (survey_bound _ _)).trans ?_
  unfold survey
  gcongr

theorem select_bound (N : Input n) (D : Fin n → Bool) (s : MomentPrune.Masks n) :
    selectFee (augment N D) (prune s N) ≤ selectPrice n (Arena.entries N) (bits n) := by
  have hb := augmented_length N D
  have hd := survey_le hb
  have ht : (Discovery.prepare (augment N D)).2 ≤ (surveyPins (augment N D)).2 := by
    rw [(surveyPins_spec _).2]
    omega
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (survey_le (entries_le s N)) hd) (ht.trans hd))
    (Nat.mul_le_mul_right _ hb)) _

end DyadicRank.MomentTwin
