import MathProofs.DyadicRank.MomentScaleOpening

/-! Remove the host factor from the auxiliary search and each blocked
leaf. The search for a field query uses the unpadded host order. -/
noncomputable section
namespace DyadicRank.MomentGrid
open Hier
open Cache.Slots.Deferred.Direct (side_bound)

def searchRow (n B : ℕ) :=
  let N := searchLimit (n+18)
  152*(Nat.clog 2 (n+19)+1) *
    (2*PrimeTable.width N*(Nat.clog 2 N+2)+(B+1)) + (B+1) + Rank48.setupCost B

theorem setup_rows (n B : ℕ) : setup n B ≤ (n+1)*searchRow n B := by
  let N := searchLimit (n+18)
  let u := 152*(Nat.clog 2 (n+19)+1)
  let v := 2*PrimeTable.width N*(Nat.clog 2 N+2)+(B+1)
  let z := B+1+Rank48.setupCost B
  have hn : N ≤ (n+1)*u := by
    dsimp only [u,N,searchLimit]
    rw [← mul_assoc (n+1)]
    exact Nat.mul_le_mul_right _ (show 8*(n+19) ≤ (n+1)*152 by omega)
  calc
    setup n B = N*v+z := by dsimp only [setup,PrimeTable.searchColumns,N,v,z]; ring
    _ ≤ (n+1)*u*v+(n+1)*z :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hn) (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
    _ = _ := by dsimp only [searchRow,N,u,v,z]; ring

def leafRow (n d B α k m j : ℕ) :=
  let R := width d 1 k
  let walk := ⌈traversalRate d j R w * rate B⌉₊
  (m*pathRate d 1 R * opColumns B + walk)*factor B α + 4*selectFee n R j

theorem leaf_rows (n d B α k m j : ℕ) (hd : d = Nat.clog 2 n) :
    leafBound n d B α 1 k m j ≤ (n+1)*leafRow n d B α k m j := by
  let R := width d 1 k
  have hs : 2*(2^d-1) ≤ (n+1)*4 := by
    have h : 2^Nat.clog 2 n ≤ 2*(n+1) := side_bound n
    rw [hd]
    omega
  have hw : ⌈(n:ℝ)*traversalRate d j R w * rate B⌉₊ ≤
      (n+1)*⌈traversalRate d j R w * rate B⌉₊ := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_succ n))
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have hp := Nat.mul_le_mul_right (opColumns B)
    (Nat.mul_le_mul_right (pathRate d 1 R) (Nat.mul_le_mul_left m (Nat.le_succ n)))
  refine (Nat.add_le_add (Nat.mul_le_mul_right (factor B α) (Nat.add_le_add hp hw))
    (Nat.mul_le_mul_right (selectFee n R j) hs)).trans_eq ?_
  rw [Nat.succ_eq_add_one]
  dsimp only [leafRow,R]
  ring

end DyadicRank.MomentGrid
