import MathProofs.DyadicRank.MomentFusionScale
import MathProofs.DyadicRank.MomentFloorGate

/-! A strict win for the keyed program forces its full request and
at least the local mass in sizing charges, regardless of admission. -/
noncomputable section
namespace DyadicRank.MomentFusion
open MomentLocal (root reduced quota)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M r : ℕ}

theorem key_lower (o : Order (Fin n)) (N : Input n) {w : Rows n p}
    (hw : ∀ j, small M (w j))
    (ha : root o (reduced N M w) p < walks (reduced N M w))
    (hb : root o (reduced N M w) p < (plan N).volume) :
    (root o (reduced N M w) p+1)*2 ≤ demand o N M w ∧
      ∀ s : Cells, root o (reduced N M w) p ≤ (run o N M w s).2 := by
  let G := reduced N M w
  have hg : (MomentPrune.build N M w).1 = G := (MomentPrune.build_spec N hw).1
  have ht : ¬ test o N G p = true := fun h =>
    (not_le.mpr hb) (((test_iff _ _ _ _).mp h).trans (min_le_right _ _))
  have hs : ¬ (MomentChoice.survey o G p).1 = true := fun h =>
    (not_le.mpr ha) ((MomentChoice.choose_iff _ _ _).mp h)
  constructor
  · change _ ≤ if test o N G p then MomentWire.port n M p else MomentChoice.request o G M p
    rw [ite_eq_right ht,MomentChoice.request,MomentChoice.work,ite_eq_right hs]
    exact MomentFloor.request_lower o G M p
  · intro s
    simp only [run,hg,ite_eq_right ht,MomentChoice.branch,ite_eq_right hs]
    exact (MomentFloor.charge_lower o G M w s).trans (Nat.le_add_left _ _)

theorem gap (o : Order (Fin n)) (N : Input n) {w : Rows n p}
    (hw : ∀ j, small M (w j)) (hn : 1 ≤ n) (hr : 1 ≤ r) (hp : 3 ≤ p)
    {m : ℕ} (hm : m = (2*r+1)^p) (he : Arena.entries N ≤ 2*n*m)
    (ht : root o (reduced N M w) p = 2^depth o*(2*r+1)^(2+p))
    (ha : 2*n*m*m ≤ walks (reduced N M w)) (hb : 2*n*m*m ≤ (plan N).volume) :
    r*quota n (Arena.entries N) r p < demand o N M w ∧
      ∀ s : Cells, r*quota n (Arena.entries N) r p < (run o N M w s).2 := by
  have hl : o.vertices.length ≤ 2^depth o := Nat.le_pow_clog (by decide) _
  rw [Arena.length_eq] at hl
  have hu := MomentShore.tree_rows o
  obtain ⟨hx,hy⟩ := scale_gap hr hp hn he hm hl (by omega)
  rw [← ht] at hx hy
  obtain ⟨hd,hc⟩ := key_lower o N hw (hy.trans_le ha) (hy.trans_le hb)
  exact ⟨hx.trans_le (le_trans (by omega) hd),fun s => hx.trans_le (hc s)⟩

end DyadicRank.MomentFusion
