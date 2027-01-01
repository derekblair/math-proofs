import MathProofs.DyadicRank.MomentDensityGate

/-! Transport exact admission, pins, protected suffix and the
two solver charges through the winning closed split. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Batch (bits)
open MomentDuo (Spec five pair_spec price answer_le)
open MomentIsland (part)
open MomentPeel (both both_iff route)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def budget (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  units o N M w * MomentFive.jointRate (bits n) (bits M) p + price n M p

set_option maxHeartbeats 1200000 in
theorem route_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) (s : Cells) :
    Spec N M w s (request o N M w) (boundary o N M w) (budget o N M w)
      (route o N M w (pick o N M w) s) := by
  let f := pick o N M w
  by_cases h : both N (pick o N M w) = true
  · have hh := MomentIsland.loopless hn f
    simp only [request,boundary,budget,units_eq,route,ite_eq_left h,MomentPeel.splitCost,
      Nat.add_mul]
    exact pair_spec ((both_iff N _).mp h).1 hp
      (answer_le o (part N f false) M w)
      (five o _ (hh false) M w hm hw hp s) (five o _ (hh true) M w hm hw hp)
  · simp only [request,boundary,budget,units_eq,route,ite_eq_right h]
    obtain ⟨ha,hb,hc⟩ := five o N hn M w hm hw hp s
    exact ⟨ha,hb,hc.trans (Nat.le_add_right _ _)⟩

end DyadicRank.MomentDensity
