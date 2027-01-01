import MathProofs.DyadicRank.StoredBuildGapSeparation

/-! The comparison also works at the word width selected for
signed reconstruction, for every weight bound up to 2^k. -/
noncomputable section
namespace DyadicRank.StoredBuild
open StoredFast (oddBits)
open WordSieve (bound rounds)
variable {b k M : ℕ}

theorem coefficient_mono (d p : ℕ) (h : b ≤ k) :
    coefficient d p b ≤ coefficient d p k := by
  have hu : StoredCut.unit (6*b+1) (StoredCut.grow p 2) ≤
      StoredCut.unit (6*k+1) (StoredCut.grow p 2) := by unfold StoredCut.unit; omega
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4
    (Nat.add_le_add_right (Nat.mul_le_mul_left (4*d*p*(d+2)) hu) _)) _)

theorem search_cap (u : ℕ) :
    8*(10*(64+u)+14)*(10*(64+u)+15) ≤ 2^(64+u) := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [Nat.add_succ 64 u,pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    refine (Nat.le_add_right _ (8*(100*u^2+12890*u+415180))).trans_eq ?_
    rw [Nat.succ_eq_add_one (64+u)]
    ring

theorem gap_width (u : ℕ) (hm : M ≤ 2^(64+u)) :
    oddBits 2 (bound (3*2^(64+u)) M 3) ≤ 64+u := by
  let k := 64+u
  have hd := gap_depth k
  rw [depth,Arena.length_eq] at hd
  have hw : Nat.clog 2 M ≤ k := Nat.clog_le_of_le_pow hm
  have ht : rounds (3*2^k) M 3 + 1 + 1 ≤ 10*k+14 := by
    rw [rounds,Hier.primeCountBound,hd]
    omega
  have hc : Nat.clog 2 (rounds (3*2^k) M 3+1+1) ≤ 10*k+14 :=
    Nat.clog_le_of_le_pow (ht.trans (Nat.lt_two_pow_self).le)
  refine (StoredFast.odd_bits_le _ _ _).trans (Nat.clog_le_of_le_pow ?_)
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 8 ht) (Nat.succ_le_succ hc)).trans (search_cap u)

theorem gap_coefficient (u : ℕ) (hm : M ≤ 2^(64+u)) :
    let k := 64+u
    13*coefficient (depth (StoredOrder.natural (3*2^k))) 3
      (oddBits 2 (bound (3*2^k) M 3)) < 2^k := by
  dsimp only
  rw [gap_depth]
  exact (Nat.mul_le_mul_left 13 (coefficient_mono _ _ (gap_width u hm))).trans_lt (gap_cutoff u)

end DyadicRank.StoredBuild
