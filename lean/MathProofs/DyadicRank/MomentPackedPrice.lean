import MathProofs.DyadicRank.MomentPackedLoop
import MathProofs.DyadicRank.MomentDensityRun

/-! Addresses refer to the used interval, independently of any
unused suffix. Count one address, one direction bit and one
payload bit per probe, separately from arithmetic columns. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Batch (bits)
open MomentTrial (base width)
open Route (Input)
variable {n : ℕ}

def spanRate (h p : ℕ) := (2+p)*(3*h)+1+(6*h+2)
def addr (h p : ℕ) := h+bits (spanRate h p)

theorem address_bound (n p : ℕ) : bits (limit (room n p) n) ≤ addr (bits n) p := by
  have ht : digits n ≤ 3*bits n := by
    have hl := Batch.bits_mono (Nat.sub_le n 1)
    have hb := Batch.bits_mul n (n-1)
    have hc := Batch.bits_mul (n*(n-1)) (n-1)
    unfold digits
    omega
  have he : limit (room n p) n ≤ n * spanRate (bits n) p := by
    rw [limit_eq,room,← Nat.mul_add,spanRate]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _) _)
  exact (Batch.bits_mono he).trans (Batch.bits_mul _ _)

theorem address_lt (n p i : ℕ) (hi : i ≤ limit (room n p) n) : i < 2^addr (bits n) p :=
  hi.trans_lt ((Batch.lt_two_pow _).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (address_bound n p)))

def scanRate (h : ℕ) := 4*h+(2*h+5*(2*h)+h*(2*h))

theorem scan_le (N : Input n) : scanProbes N ≤ base N * scanRate (bits n) := by
  have hn : n ≤ base N := by unfold base; omega
  have he : Arena.entries N ≤ base N := Nat.le_add_left _ _
  have hc := (MomentLink.store_spec N).2.2.trans (Nat.mul_le_mul_right _ he)
  have hm := (MomentLink.moves_le N).trans (Nat.mul_le_mul_right _ hn)
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hn))
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right (2*bits n) he)
      (Nat.mul_le_mul_left 5 hc)) (Nat.mul_le_mul_right (2*bits n) hm))).trans_eq ?_
  unfold scanRate
  ring

def probeRate (h : ℕ) := scanRate h+(h+3*(2*h))+(h+3*MomentTicket.width h)+(h+1)*(6*h+2)
def columnRate (h : ℕ) := 2*h+2*h+MomentTicket.width h+(h+1)*MomentDensity.columns h

def probesAll (N : Input n) := probesTotal N+n*((bits n+1)*(6*bits n+2))
def columnsAll (N : Input n) := adders N+n*((bits n+1)*MomentDensity.columns (bits n))

theorem probes_le (N : Input n) : probesAll N ≤ base N * probeRate (bits n) := by
  have hn : n ≤ base N := by unfold base; omega
  rw [probeRate,Nat.mul_add (base N),Nat.mul_add (base N),Nat.mul_add (base N)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (scan_le N)
    (Nat.mul_le_mul_right _ hn)) (Nat.mul_le_mul_right _ hn)) (Nat.mul_le_mul_right _ hn)

theorem columns_le (N : Input n) : columnsAll N ≤ base N * columnRate (bits n) := by
  have hn : n ≤ base N := by unfold base; omega
  have he : Arena.entries N ≤ base N := Nat.le_add_left _ _
  rw [columnRate,Nat.mul_add (base N),Nat.mul_add (base N),Nat.mul_add (base N)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    ((MomentLink.store_spec N).2.2.trans (Nat.mul_le_mul_right _ he))
    (Nat.mul_le_mul_right _ hn)) (Nat.mul_le_mul_right _ hn)) (Nat.mul_le_mul_right _ hn)

def fee (N : Input n) (p : ℕ) :=
  probesAll N*(addr (bits n) p+2)+columnsAll N

def extra (h p : ℕ) := probeRate h*(addr h p+2)+columnRate h

theorem fee_le (N : Input n) (p : ℕ) : fee N p ≤ base N * extra (bits n) p := by
  rw [extra,Nat.mul_add,← Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (probes_le N)) (columns_le N)

end DyadicRank.MomentPacked
