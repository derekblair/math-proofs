import MathProofs.HasseJump.BagInspect
import MathProofs.HasseJump.BagScanCost
import MathProofs.HasseJump.BagRowsCost

/-! # Two polynomial tests on arbitrary numerical tapes

A reported width must equal the measured width. A width allowance
only needs to be large enough. Neither check runs a separator search.
-/

namespace HasseJump.Frontier
open HasseTreedepth Param

namespace BagTree
open Transfer.Traversal

variable {M : CostModel}

theorem pts_inspect : PTS M fun x : Poset × Tape => inspect x.1 x.2 := by
  have n : PTS M fun x : Poset × Tape => x.1.code.N :=
    (PTS.fst.comp pts_posetCode).comp pts_N
  have data := n.pair PTS.snd
  exact ((PTS.snd.comp pts_shapeBit).and' (data.comp pts_inRange)).and'
    ((PTS.snd.comp pts_cleanRows).and' ((data.comp pts_allConnected).and' pts_covered))

theorem pts_inspectWidth : PTS M fun x : Poset × ℕ × Tape =>
    inspectWidth x.1 x.2.1 x.2.2 :=
  (PTS.eq' (PTS.snd.snd'.comp pts_bagWidth) PTS.snd.fst').and'
    ((PTS.fst.pair PTS.snd.snd').comp pts_inspect)

def within (P : Poset) (k : ℕ) (w : Tape) : Bool :=
  inspect P w && decide (width w ≤ k)

theorem within_iff (P : Poset) (k : ℕ) (w : Tape) :
    within P k w = true ↔ ∃ T : BagTree (Fin P.code.N), w = write Fin.val T ∧
      Valid (HasseAdj P.code.rel) T k := by
  rw [within,Bool.and_eq_true,inspect_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨T,rfl,h⟩,le⟩
    exact ⟨T,rfl,h.full,(width_le Fin.val T k).mp le⟩
  · rintro ⟨T,rfl,h⟩
    exact ⟨⟨T,rfl,h.full,(width_le Fin.val T _).mp le_rfl⟩,(width_le Fin.val T k).mpr h.small⟩

theorem pts_within : PTS M fun x : Poset × ℕ × Tape => within x.1 x.2.1 x.2.2 :=
  ((PTS.fst.pair PTS.snd.snd').comp pts_inspect).and'
    (PTS.le' (PTS.snd.snd'.comp pts_bagWidth) PTS.snd.fst')

end BagTree

/-- Polynomial cost for the answer to the position-based test, even on
tapes with no decoding and on claims larger than the order. -/
theorem Transfer.Traversal.pts_bagsBit {M : CostModel} :
    PTS M fun x : Poset × ℕ × BagTree.Tape =>
      Transfer.Traversal.bagsBit x.1 x.2.1 x.2.2 :=
  BagTree.pts_inspectWidth.of_eq fun x => (BagTree.inspectWidth_eq x.1 x.2.1 x.2.2).symm

end HasseJump.Frontier
