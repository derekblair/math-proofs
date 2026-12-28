import MathProofs.DyadicRank.MomentDensityRun
import MathProofs.DyadicRank.MomentDuoGap

/-! A single vertex seeing all others suffices to prevent every
live split. The floor after the outer probe applies even on failure. -/
noncomputable section
namespace DyadicRank.MomentDensity
open MomentIsland (Closed)
open MomentLocal (root reduced)
open MomentPeel (both)
open MomentWire (Cells answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n M r p : ℕ} {N : Input n} {w : Rows n 3}

def Joined (N : Input n) := ∀ f, Closed N f → ∀ x y, f x = f y

theorem hub (u : Fin n) (hu : ∀ x, x ≠ u → x ∈ N u ∨ u ∈ N x) : Joined N := by
  intro f hf x y
  have he (v : Fin n) : f u = f v := by
    by_cases h : v = u
    · rw [h]
    · exact (hu v h).elim (hf u v) (fun e => (hf v u e).symm)
  exact (he x).symm.trans (he y)

theorem idle (hj : Joined N) (f : MomentTrial.Colour n) : ¬ both N f = true := by
  intro h
  obtain ⟨hc,hl,hr⟩ := (MomentPeel.both_iff _ _).mp h
  obtain ⟨x,hx,_⟩ := (MomentPeel.live_iff _ _ _).mp hl
  obtain ⟨y,hy,_⟩ := (MomentPeel.live_iff _ _ _).mp hr
  exact Bool.false_ne_true (hx.symm.trans ((hj f hc x y).trans hy))

theorem unchanged (o : Order (Fin n)) (M : ℕ) (w : Rows n p) (hj : Joined N) :
    units o N M w = MomentFive.units o N M w ∧ request o N M w = MomentFive.request o N M w := by
  simp [units_eq,request,idle hj]

set_option maxHeartbeats 1200000 in
theorem floor (o : Order (Fin n)) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hj : Joined N) (hl : MomentDuo.Large o N M w r)
    (s : Cells) (hs : answerBits n M 3 ≤ s.length) :
    root o (reduced N M w) 3 ≤ (run o N M w s).2 := by
  obtain ⟨_,ha,hb,hc,hi⟩ := hl
  have hk := (select_spec o N w hm hw (by decide) s hs).2.1
  have ht := ((MomentResident.overlay o (reduced N M w) hm (by decide : 0 < 3)).trans hs).trans_eq
    hk.size.symm
  have hf := MomentFive.floor o N hw ha hb hc (select o N M w s).2.1 ht
  rw [min_eq_right hi.le] at hf
  simp only [run,(MomentWire.probe_eq (answerBits n M 3) s).1,decide_eq_true hs,ite_eq_left rfl,MomentPeel.route,
    ite_eq_right (idle hj (select o N M w s).1.1)]
  exact hf.trans (Nat.le_add_left _ _)

end DyadicRank.MomentDensity
