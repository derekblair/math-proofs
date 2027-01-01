import MathProofs.DyadicRank.StoredNetGridPorts

/-! A square pays for both padded inputs, even when an input block
is copied for several products. The sum starts with one zero per
actual output, including when the contracted dimension is zero. -/
noncomputable section
namespace DyadicRank.StoredNet
open TileGrid (count block)
variable {d z e S : ℕ}

theorem grid_cover (hd : 0 < d) (n : ℕ) : n ≤ count n d * d := by
  have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((n+d-1)/d))
  rw [Nat.succ_mul] at h
  unfold count
  omega

theorem grid_count (hd : 0 < d) (hz : z ≤ S) (e : ℕ) :
    count z d * count e d ≤ count d d * count S d * count e d := by
  have hp : 0 < count d d := Nat.zero_lt_of_lt (block hd (⟨0,hd⟩ : Fin d)).isLt
  exact Nat.mul_le_mul_right _ ((MomentGrid.count_mono d hz).trans (Nat.le_mul_of_pos_left _ hp))

theorem grid_price (b : ℕ) (hd : 0 < d) (hz : z ≤ S) (e : ℕ) :
    Fintype.card (GridCell d z e ⊕ GridCell d z e) * 2 +
    Fintype.card (GridBatch d z e) * (48^Nat.clog 4 d * (10000*(b+1))) +
    Fintype.card (Fin d × Fin e) * (1+count z d*3) ≤
      10*StoredFast.gridCost b d d S e + d*e := by
  rw [Fintype.card_sum]
  simp only [GridCell,cell_card]
  simp only [GridBatch,Fintype.card_prod,Fintype.card_fin]
  let m := Nat.clog 4 d
  let L := 48^m * (10000*(b+1))
  let t := count z d * count e d
  let u := count d d * count S d * count e d
  have h : 16^m ≤ L := (Nat.pow_le_pow_left (by decide : 16 ≤ 48) m).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  calc
    _ = t*(4*16^m+L)+3*count z d*d*e+d*e := by unfold t L m; ring
    _ ≤ t*(4*L+L)+3*count z d*d*(count e d*d)+d*e :=
      Nat.add_le_add_right (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _))
        (Nat.mul_le_mul_left _ (grid_cover hd e))) _
    _ = t*(5*L+3*d^2)+d*e := by unfold t; ring
    _ ≤ u*(10*(L+2*d^2))+d*e :=
      Nat.add_le_add_right (Nat.mul_le_mul (grid_count hd hz e) (by omega)) _
    _ = 10*(u*(L+2*d^2))+d*e := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ _)) _

end DyadicRank.StoredNet
