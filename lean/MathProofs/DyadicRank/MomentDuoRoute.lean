import MathProofs.DyadicRank.MomentDuoGate

/-! A separate choice on each side costs the sum of the two
minima. Neither a rank nor a formula size is provided to the gate. -/
noncomputable section
namespace DyadicRank.MomentDuo
open Batch (bits)
open MomentIsland (test side part)
open MomentWire (Cells answerBits)
open MomentFive (jointRate)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

theorem answer_le (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    answerBits n M p ≤ MomentFive.request o N M w :=
  (le_max_right _ _).trans (MomentFive.interval o N M w).1

theorem saved (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (h : test N (side o) = true) :
    let C := MomentFive.request o (half o N false) M w
    let D := MomentFive.request o (half o N true) M w
    request o N M w + min (C-answerBits n M p) D = C+D := by
  rw [request,ite_eq_left h]
  exact saving (answer_le o (half o N false) M w) (MomentFive.request o (half o N true) M w)

set_option maxHeartbeats 1200000 in
theorem route_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) :
    Spec N M w s (request o N M w) (boundary o N M w)
      (units o N M w * jointRate (bits n) (bits M) p + price n M p)
      (route o N M w (side o) s) := by
  by_cases h : test N (side o) = true
  · have hh := MomentIsland.loopless hn (side o)
    rw [request,boundary,units,route,ite_eq_left h,ite_eq_left h,ite_eq_left h,ite_eq_left h,Nat.add_mul]
    exact pair_spec ((MomentIsland.test_iff N (side o)).mp h) hp
      (answer_le o (part N (side o) false) M w)
      (five o _ (hh false) M w hm hw hp s) (five o _ (hh true) M w hm hw hp)
  · rw [request,boundary,units,route,ite_eq_right h,ite_eq_right h,ite_eq_right h,ite_eq_right h]
    obtain ⟨ha,hb,hc⟩ := five o N hn M w hm hw hp s
    exact ⟨ha,hb,hc.trans (Nat.le_add_right _ _)⟩

end DyadicRank.MomentDuo
