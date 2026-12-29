import MathProofs.DyadicRank.StoredNetGridPorts

/-! Contract the full square lanes and then sum over the blocks.
The arithmetic decoder makes precisely the image of the inner
index contribute, with no positivity assumption on either axis. -/
noncomputable section
namespace DyadicRank.StoredNet
open TileGrid (count)
open Tape.Formula (value)
variable {d z e : ℕ} {R : Type} [CommRing R]

theorem gridFind_pair (hd : 0 < d) {n : ℕ} (i : Fin n) :
    gridFind d n ((gridLoc hd i).1,(gridLoc hd i).2) = some i := gridFind_loc hd i

theorem grid_dot (hd : 0 < d) (v : GridInput d z e → R) (i : Fin d) (j : Fin e) :
    (∑ a : Fin (count z d), ∑ k : Fin (4^Nat.clog 4 d),
      value v (gridPorts d z e (.inl ((a,(gridLoc hd j).1),gridLift i,k))) *
      value v (gridPorts d z e (.inr ((a,(gridLoc hd j).1),k,(gridLoc hd j).2)))) =
      ∑ k, v (.inl (i,k)) * v (.inr (k,j)) := by
  let f := fun x : GridPos d z =>
    value v (gridPorts d z e (.inl ((x.1,(gridLoc hd j).1),gridLift i,x.2))) *
    value v (gridPorts d z e (.inr ((x.1,(gridLoc hd j).1),x.2,(gridLoc hd j).2)))
  change (∑ a, ∑ k, f (a,k)) = _
  rw [← Fintype.sum_prod_type f]
  symm
  apply Fintype.sum_of_injective (gridLoc hd) (gridLoc_injective hd)
  · rintro ⟨a,k⟩ h
    simp only [f,gridPorts,gridRow_lift,gridFind_miss hd h,gridPair,value,Int.cast_zero,zero_mul]
  · intro k
    simp only [f,gridPorts,gridRow_lift,gridFind_pair,gridPair,value]

end DyadicRank.StoredNet
