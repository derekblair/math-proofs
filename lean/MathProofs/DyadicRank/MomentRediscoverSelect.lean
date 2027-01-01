import MathProofs.DyadicRank.MomentRediscoverPort

/-! The only value of the postorder computation used here is v.
Sharing this argument avoids a second tree evaluation on a fallback. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open Cache.Slots.Deferred.Direct (surveyPins)
open MomentFusion (fee labels score)
open MomentLocal (reduced)
open MomentWire (Cells port)
open MomentChoice (Reply)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def route (o : Order (Fin n)) (N G : Input n) (M : ℕ) (w : Rows n p)
    (v : ℕ) (s : Cells) : Reply n M p :=
  if prefer N G v then deliver (panel G) M w s
  else if (labels N).1.volume ≤ v then MomentFusion.rectangle N M w s
  else if v = MomentTwin.walkCount (surveyPins G).1 then MomentChoice.walk G M w s
  else MomentReuse.run o G M w s

def choose (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  let G := reduced N M w
  prefer N G (score o G p)

def request (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  if choose o N M w then port n M p else MomentFusion.demand o N M w

def boundary (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  if choose o N M w then 0 else MomentFusion.boundary o N M w

def solve (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) : Reply n M p :=
  let G := reduced N M w
  let y := route o N G M w (score o G p) s
  (y.1,fee o N M w+y.2)

theorem on_open (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (s : Cells) (h : choose o N M w = true) :
    let y := deliver (panel (reduced N M w)) M w s
    solve o N M w s = (y.1,fee o N M w+y.2) := by
  unfold choose at h
  simp only [solve,route,ite_eq_left h]

theorem fallback (o : Order (Fin n)) (N : Input n) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (s : Cells) (h : ¬ choose o N M w = true) :
    solve o N M w s = MomentFusion.run o N M w s := by
  let G := reduced N M w
  have hg : (MomentPrune.build N M w).1 = G := (MomentPrune.build_spec N hw).1
  have hs : (MomentChoice.survey o G p).1 =
      decide (score o G p = MomentTwin.walkCount (surveyPins G).1) := rfl
  change ¬ prefer N G (score o G p) = true at h
  have he : reduced N M w = G := rfl
  simp only [solve,route,he,ite_eq_right h,MomentFusion.run,hg,MomentFusion.test,
    MomentChoice.branch,hs,decide_eq_true_eq]

theorem solve_iff (o : Order (Fin n)) (N : Input n) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (s : Cells) :
    (solve o N M w s).1 ≠ none ↔ request o N M w ≤ s.length := by
  rw [request]
  split
  next h =>
    rw [on_open o N M w s h]
    exact deliver_iff _ _ _ _
  next h =>
    rw [fallback o N w hw s h]
    exact MomentFusion.run_iff o N w hw s

end DyadicRank.MomentRediscover
