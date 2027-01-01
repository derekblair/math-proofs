import MathProofs.DyadicRank.FermatFramed
import MathProofs.DyadicRank.MomentFastHost

/-! If the exclusion product has at most L*n logarithmic bits and
at most t primes are requested, one row suffices to express the
candidate count and operand size up to the common factor n+1. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
variable {n L D k t : ℕ}

def tableCap (n L t : ℕ) := searchLimit (t+L*n)

def tableRow (n L t : ℕ) := 8*(t+L+1)*(Nat.clog 2 (t+L*n+1)+1)

theorem candidates_rows (n L t : ℕ) : tableCap n L t ≤ (n+1)*tableRow n L t := by
  have h : t+L*n+1 ≤ (n+1)*(t+L+1) := by
    rw [add_mul n 1,one_mul,mul_add n,mul_add n,mul_comm L n]
    omega
  refine (Nat.mul_le_mul_right (Nat.clog 2 (t+L*n+1)+1) (Nat.mul_le_mul_left 8 h)).trans_eq ?_
  unfold tableRow
  ring

def massRow (n L t : ℕ) :=
  L+1 + 2*((tableRow n L t+1)*Batch.bits (tableCap n L t)+1)

theorem operand_rows (hd : Nat.clog 2 D ≤ L*n) (hk : k ≤ t) :
    Batch.bits D + 2*PrimeTable.tableBits (PrimeTable.limitFor D k) ≤ (n+1)*massRow n L t := by
  let N := PrimeTable.limitFor D k
  have hN : N ≤ tableCap n L t := PrimeTable.monotone (Nat.add_le_add hk hd)
  have he : Batch.bits D ≤ (n+1)*(L+1) := by
    have hu : D ≤ 2^(L*n) := (Nat.le_pow_clog (by decide : 1 < 2) D).trans
      (Nat.pow_le_pow_right (by decide) hd)
    have hv : Batch.bits D ≤ L*n+1 := by
      apply Batch.bits_le
      rw [pow_succ]
      have hp : 0 < 2^(L*n) := by positivity
      omega
    refine hv.trans ?_
    rw [add_mul n 1,one_mul,mul_add n,mul_comm L n]
    omega
  have ha := Nat.add_le_add (hN.trans (candidates_rows n L t)) (Nat.succ_pos n)
  have hb := Nat.add_le_add (Nat.mul_le_mul ha (Batch.bits_mono hN)) (Nat.succ_pos n)
  refine (Nat.add_le_add he (Nat.mul_le_mul_left 2 hb)).trans_eq ?_
  unfold massRow
  rw [Nat.succ_eq_add_one]
  ring

end DyadicRank.Cache.Slots.Deferred.Direct
