import MathProofs.DyadicRank.StoredCapacitySearch
import MathProofs.DyadicRank.StoredFastTile

/-! The two real ceilings in the signed size formula can be
computed exactly, even when the rank is a perfect fifth power. -/
namespace DyadicRank.StoredCapacity
open MomentGrid (rankScale w)
open StoredFast (gridRate tileRate)

theorem fifth_cut {t : ℝ} {x : ℕ} (ht : 0 ≤ t) (he : t^5 = (x : ℝ)) (i : ℕ) :
    ⌈t⌉₊ ≤ i ↔ x ≤ i^5 := by
  rw [Nat.ceil_le]
  constructor
  · intro h
    have hu := pow_le_pow_left₀ ht h 5
    rw [he] at hu
    exact_mod_cast hu
  · intro h
    by_contra! hh
    have hu := pow_lt_pow_left₀ hh (Nat.cast_nonneg _) (by decide : (5:ℕ) ≠ 0)
    rw [he] at hu
    exact (not_lt.mpr h) (by exact_mod_cast hu)

def degree (p : ℕ) := 5*p-p/2
def gridBase (b : ℕ) := 4*(10000*(b+1)+2)

theorem rank_cut (r p i : ℕ) :
    rankScale r p ≤ i ↔ r^degree p * 2^0 ≤ i^5 := by
  have he : exponent p w * ((5 : ℕ) : ℝ) = (degree p : ℝ) := by
    rw [exponent,w,degree,Nat.cast_sub (by omega : p/2 ≤ 5*p)]
    push_cast
    ring
  unfold rankScale
  apply fifth_cut (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),he,Real.rpow_natCast,pow_zero,mul_one,Nat.cast_pow]

theorem grid_cut (b i : ℕ) :
    gridRate b ≤ i ↔ gridBase b ^ 5 * 2^28 ≤ i^5 := by
  have ht : ((4:ℝ)^w)^5 = (2:ℝ)^28 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num [w]
  have he : 4*tileRate b = (gridBase b : ℝ) * (4:ℝ)^w := by
    unfold tileRate gridBase
    push_cast
    ring
  rw [gridRate,he]
  apply fifth_cut (by positivity)
  rw [mul_pow,ht,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]

def scales (r p b : ℕ) :=
  let R := radical r (degree p) 0
  let G := radical (gridBase b) 5 28
  (R.1,G.1,R.2+G.2)

def searchFee (r p b : ℕ) :=
  fee (width r (degree p) 0) (degree p) + fee (width (gridBase b) 5 28) 5

theorem scales_spec {r : ℕ} (hr : 1 ≤ r) (p b : ℕ) :
    scales r p b = (rankScale r p,gridRate b,searchFee r p b) := by
  have hg : 1 ≤ gridBase b := by unfold gridBase; omega
  simp only [scales,radical_spec hr (rank_cut r p),radical_spec hg (grid_cut b),searchFee]

end DyadicRank.StoredCapacity
