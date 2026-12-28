import MathProofs.DyadicRank.StoredFastGridBlocks

/-! One literal zero suffices for every tile and every empty sum.
The price keeps a two-gate allowance per output position of a tile
although accumulating the purchased partial products uses one. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset
open StoredCut (Pool Can RingAt)
open MomentGrid (slot)
open scoped Classical
variable {I X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {q b d : ℕ} [Fact q.Prime]

def gridCost (b d x k y : ℕ) :=
  TileGrid.count x d * TileGrid.count k d * TileGrid.count y d *
    (48^Nat.clog 4 d * (10000*(b+1)) + 2*d^2) + 1

set_option maxHeartbeats 1200000 in
theorem grid (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (U : Pool I) (hd : 0 < d)
    (A : X → Z → RingAt I q) (B : Z → Y → RingAt I q)
    (ha : ∀ i j, Can U 0 (A i j)) (hb : ∀ i j, Can U 0 (B i j)) :
    ∃ W : Pool I, W.card ≤ gridCost b d (Fintype.card X) (Fintype.card Z) (Fintype.card Y) ∧
      ∀ i j, Can (U ∪ W) 0 (∑ k, A i k * B k j) := by
  have hz : Can U 1 (0 : RingAt I q) := StoredCut.zero U
  obtain ⟨S,hs,hz'⟩ := hz.paid
  have ha' (i : X) (j : Z) : Can (U ∪ S) 0 (A i j) := (ha i j).mono subset_union_left le_rfl
  have hb' (i : Z) (j : Y) : Can (U ∪ S) 0 (B i j) := (hb i j).mono subset_union_left le_rfl
  obtain ⟨T,ht,he⟩ := gridBlocks hq ho (U ∪ S) hz' (gridPad hd A) (gridPad hd B)
    (gridPad_free hd hz' A ha') (gridPad_free hd hz' B hb')
  refine ⟨S ∪ T,(card_union_le _ _).trans ((Nat.add_le_add hs ht).trans ?_),?_⟩
  · rw [add_comm 1]
    unfold gridCost tileCost
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (show d^2 ≤ 2*d^2 by omega) _)) _
  · intro i j
    rw [← union_assoc,← gridPad_dot hd A B i j]
    exact he (slot hd i) (slot hd j)

end DyadicRank.StoredFast
