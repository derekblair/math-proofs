import MathProofs.DyadicRank.MomentPeelGate

/-! Admission includes the second probe after saving the first
answer. The exceptional case uses exactly the original port. -/
noncomputable section
namespace DyadicRank.MomentPeel
open Batch (bits)
open MomentIsland (part)
open MomentWire (Cells answerBits seedBits)
open MomentDuo (Spec five pair_spec price answer_le)
open MomentFive (jointRate)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

theorem reach (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    let Y := answerBits n M p
    let S := seedBits n M p
    request o N M w = max (max (boundary o N M w) Y) (if both N (colour N) then Y+S else S) := by
  simp only [request,boundary,MomentDuo.five_request,MomentDuo.capacity,MomentSplice.edge,
    MomentWire.port]
  split_ifs <;> omega

theorem span_le (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    max (boundary o N M w) (answerBits n M p) ≤ request o N M w := by
  rw [reach]
  exact le_max_left _ _

set_option maxHeartbeats 1200000 in
theorem route_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) :
    Spec N M w s (request o N M w) (boundary o N M w)
      (units o N M w * jointRate (bits n) (bits M) p + price n M p)
      (route o N M w (colour N) s) := by
  by_cases h : both N (colour N) = true
  · have hh := MomentIsland.loopless hn (colour N)
    rw [request,boundary,units,route,ite_eq_left h,ite_eq_left h,ite_eq_left h,ite_eq_left h,splitCost,Nat.add_mul]
    exact pair_spec ((both_iff N _).mp h).1 hp
      (answer_le o (part N (colour N) false) M w)
      (five o _ (hh false) M w hm hw hp s) (five o _ (hh true) M w hm hw hp)
  · rw [request,boundary,units,route,ite_eq_right h,ite_eq_right h,ite_eq_right h,ite_eq_right h]
    obtain ⟨ha,hb,hc⟩ := five o N hn M w hm hw hp s
    exact ⟨ha,hb,hc.trans (Nat.le_add_right _ _)⟩

end DyadicRank.MomentPeel
