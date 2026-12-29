import MathProofs.DyadicRank.MomentChoiceOutput
import MathProofs.DyadicRank.MomentTwinBits

/-! The rectangle candidate uses the original support. Compare it
with the two counts on the survivors, without listing any jobs. -/
noncomputable section
namespace DyadicRank.MomentFusion
open Batch (bits)
open MomentTwin (mixed augment candidate mark surveys canonical)
open MomentChoice (jobs measure)
open MomentLocal (reduced)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def labels (N : Input n) :=
  let c := candidate N true
  let a := mark N c.1.left
  let d := MomentTwin.discover (augment N a.1)
  (d.1,c.2+d.2+a.2)

def plan (N : Input n) := (labels N).1.plan (augment N (mixed N))

theorem sound (N : Input n) : (plan N).Sound N :=
  MomentTwin.Maps.sound (D := mixed N) (MomentTwin.canonical_valid _)

theorem volume (N : Input n) :
    (plan N).volume = (canonical (augment N (mixed N))).volume :=
  (labels N).1.volume_eq (augment N (mixed N))

theorem labels_le (N : Input n) : (labels N).2 ≤ surveys true (bits n) n (Arena.entries N) := by
  have hf := (MomentTwin.discover_spec (MomentTwin.uniform N true)
    (MomentTwin.augmented_length N (fun _ => true))).2
  have hg := (MomentTwin.discover_spec _ (MomentTwin.augmented_length N (mixed N))).2
  exact Nat.add_le_add (Nat.add_le_add hf hg)
    (MomentTwin.mark_eq N (candidate N true).1.left).le

def score (o : Order (Fin n)) (G : Input n) (p : ℕ) :=
  let v := Cache.Slots.Deferred.Direct.surveyPins G
  measure o G p (MomentTwin.walkCount v.1)

theorem score_eq (o : Order (Fin n)) (G : Input n) (p : ℕ) :
    score o G p = jobs o G p := by
  dsimp only [score,jobs]
  rw [MomentTwin.counted,MomentChoice.measure_eq]

def test (o : Order (Fin n)) (N G : Input n) (p : ℕ) :=
  decide ((labels N).1.volume ≤ score o G p)

theorem test_iff (o : Order (Fin n)) (N G : Input n) (p : ℕ) :
    test o N G p = true ↔ (plan N).volume ≤ jobs o G p := by
  rw [test,decide_eq_true_eq,score_eq,volume] <;> rfl

def count (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  n+1+Arena.entries N + min (plan N).volume (jobs o (reduced N M w) p)

theorem count_le (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    count o N M w ≤ MomentChoice.units o N M w :=
  Nat.add_le_add_left (min_le_right _ _) _

end DyadicRank.MomentFusion
