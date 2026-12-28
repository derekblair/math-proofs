import MathProofs.DyadicRank.StoredCutHost
import MathProofs.DyadicRank.MomentGrid

/-! Place the rectangular inputs in whole tiles. A single available
zero supplies every unused row, column and contracted coordinate. -/
noncomputable section
namespace DyadicRank.StoredFast
open StoredCut (Pool Scalar Can)
open MomentGrid (Slots slot slot_injective fill fill_slot)
open scoped Classical
variable {I K X Y Z : Type} [CommRing K] [Fintype X] [Fintype Y] [Fintype Z]
  {d : ℕ} {U : Pool I}

def gridPad (hd : 0 < d) (A : X → Y → K) (i : Slots X d) (j : Slots Y d) : K :=
  fill hd (fun x => fill hd (A x) j) i

theorem gridPad_dot (hd : 0 < d) (A : X → Z → K) (B : Z → Y → K) (i : X) (j : Y) :
    (∑ z : Slots Z d, gridPad hd A (slot hd i) z * gridPad hd B z (slot hd j)) =
      ∑ k, A i k * B k j := by
  symm
  apply Fintype.sum_of_injective (slot (I := Z) hd) (slot_injective hd)
  · intro z hz
    rw [gridPad,fill_slot,fill,dite_eq_right hz,zero_mul]
  · intro k
    simp only [gridPad,fill_slot]

theorem gridFill_free (hd : 0 < d) (hz : Can U 0 (0 : Scalar I K)) (f : X → Scalar I K)
    (hf : ∀ x, Can U 0 (f x)) (i : Slots X d) : Can U 0 (fill hd f i) := by
  rw [fill]
  split
  · exact hf _
  · exact hz

theorem gridPad_free (hd : 0 < d) (hz : Can U 0 (0 : Scalar I K))
    (A : X → Y → Scalar I K) (ha : ∀ x y, Can U 0 (A x y))
    (i : Slots X d) (j : Slots Y d) : Can U 0 (gridPad hd A i j) :=
  gridFill_free hd hz (fun x => fill hd (A x) j)
    (fun x => gridFill_free hd hz (A x) (ha x) j) i

theorem squarePad_free (D : ℕ) (hz : Can U 0 (0 : Scalar I K))
    (A : Fin d → Fin d → Scalar I K) (ha : ∀ i j, Can U 0 (A i j))
    (i j : Fin D) : Can U 0 (SevenProduct.pad D (Matrix.of A) i j) := by
  simp only [SevenProduct.pad,Matrix.of_apply]
  split
  · split
    · exact ha _ _
    · exact hz
  · exact hz

end DyadicRank.StoredFast
