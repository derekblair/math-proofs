import MathProofs.DyadicRank.StoredUniformSquare

/-! A capacity bound for one shore. The d by e accumulator
pointer array and the features are separate from the tile loops. -/
noncomputable section
namespace DyadicRank.StoredUniform
open TileGrid (count)
open MomentGrid (rankScale)
open StoredFast (gridCost gridRate)

def tileWords (d S e : ℕ) :=
  let m := Nat.clog 4 d
  count S d * count e d * (words m + 8*16^m)

theorem tile_fit {d : ℕ} (hd : 0 < d) (S e : ℕ) :
    tileWords d S e ≤ gridCost 0 d d S e := by
  have hc : count d d = 1 := by
    have hu := MomentGrid.single hd (le_refl d)
    have hl : 0 < count d d := by
      unfold count
      exact Nat.div_pos (by omega) hd
    omega
  unfold tileWords gridCost
  rw [hc, one_mul]
  refine le_trans ?_ (Nat.le_add_right _ _)
  apply Nat.mul_le_mul_left
  refine (tile_words _).trans ?_
  omega

theorem grid_fit {R p S : ℕ} (hr : 1 ≤ R) (hp : 3 ≤ p) (hs : R^(p/2) ≤ S) :
    tileWords (R^(p/2)) S (R^(p-p/2)) ≤ S*rankScale R p*gridRate 0+1 :=
  (tile_fit (pow_pos hr _) _ _).trans (StoredFast.grid_upper 0 hr hp hs)

end DyadicRank.StoredUniform
