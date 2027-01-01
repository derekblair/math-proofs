import MathProofs.DyadicRank.StoredFastGridPad
import MathProofs.DyadicRank.StoredFastSquare

/-! Pad each tile to a power of four for the recursive product.
Discard the unused outer lanes after computing all entries. -/
noncomputable section
namespace DyadicRank.StoredFast
open StoredCut (Pool RingAt Can)
open SevenProduct (Sq pad crop_mul)
open scoped Classical
variable {I : Type} {q b d : ℕ} [Fact q.Prime]

def tileCost (b d : ℕ) := 48^Nat.clog 4 d * (10000*(b+1))

theorem gridTile (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (U : Pool I)
    (hz : Can U 0 (0 : RingAt I q)) (A B : Fin d → Fin d → RingAt I q)
    (ha : ∀ i j, Can U 0 (A i j)) (hb : ∀ i j, Can U 0 (B i j)) :
    ∃ W : Pool I, W.card ≤ tileCost b d ∧ ∀ i j, Can (U ∪ W) 0 (∑ k, A i k * B k j) := by
  let m := Nat.clog 4 d
  have hd : d ≤ 4^m := Nat.le_pow_clog (by decide : 1 < 4) d
  obtain ⟨W,hw,he⟩ := square hq ho U m
    (fun i j => pad (4^m) (Matrix.of A) i j) (fun i j => pad (4^m) (Matrix.of B) i j)
    (squarePad_free _ hz A ha) (squarePad_free _ hz B hb)
  refine ⟨W,hw,fun i j => ?_⟩
  have ht := congrArg (fun T : Sq (RingAt I q) d => T i j)
    (crop_mul hd (Matrix.of A) (Matrix.of B))
  simp only [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.of_apply] at ht
  rw [← ht]
  exact he (Fin.castLE hd i) (Fin.castLE hd j)

end DyadicRank.StoredFast
