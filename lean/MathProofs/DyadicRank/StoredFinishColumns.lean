import MathProofs.DyadicRank.StoredFinishSigned
import MathProofs.DyadicRank.StoredIndexStart
import MathProofs.DyadicRank.WordInverse

/-! Exact full-adder columns for the local suffix, independently of
the word values seen by the port. The two weight-conversion passes,
addressing and the playback itself are separate. The functions of
indices in the sum describe the operands, without a history bank. -/
noncomputable section
namespace DyadicRank.StoredFinish
open Arena (Word)
open Batch (bits lt_two_pow)
open StoredIndex (increment_cost)
open Bits (times times_cost plus_cost power productCost)
open Radix.Joint (Seed seed adjust valueFee commonFee)
variable {s k t : ℕ}

theorem wide_columns (k m b y : ℕ) : (Wide.multiply k m b y).2 = 2*k*b := by
  induction b generalizing y with
  | zero => rfl
  | succ b ih =>
    simp only [Wide.multiply,ih,increment_cost]
    ring

theorem power_columns (b q x j y : ℕ) : (power b q x j y).2 = 2*j*productCost b := by
  induction j generalizing y with
  | zero => simp [power]
  | succ j ih =>
    simp only [power,ih,times_cost,productCost]
    ring

theorem shared_columns (b k B m q : ℕ) :
    (seed b k B m q).columns + (Wide.multiply k m (b+1) q).2 = commonFee b k := by
  simp only [seed,Radix.reduceNat,times_cost,Bits.reciprocal,power_columns,wide_columns,
    commonFee,Radix.Joint.seedFee,Radix.Joint.productFee]

def siteColumns (b k m q : ℕ) (c : Seed) (x : Word k) (u g : ℕ) :=
  let y := times b q u b g
  y.2 + (adjust b k m q c ⟨x.val,0,0⟩ (y.1,0)).columns

theorem site_columns (b k m q : ℕ) (c : Seed) (x : Word k) (u g : ℕ) :
    siteColumns b k m q c x u g = productCost b + valueFee b k := by
  simp only [siteColumns,adjust,Radix.Joint.localDigit,Radix.reduceNat,WordSieve.subtract,
    plus_cost,times_cost,wide_columns,increment_cost,valueFee,WordSieve.addCost,productCost]
  ring

def turnColumns (b k B m q : ℕ) (x : Fin s → Word k) (u g : Fin s → ℕ) :=
  let c := seed b k B m q
  c.columns + (Wide.multiply k m (b+1) q).2 +
    ∑ i, siteColumns b k m q c (x i) (u i) (g i)

theorem turn_columns (b k B m q : ℕ) (x : Fin s → Word k) (u g : Fin s → ℕ) :
    turnColumns b k B m q x u g = commonFee b k + s*(productCost b + valueFee b k) := by
  simp only [turnColumns,shared_columns,site_columns,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul]

def compactColumns (B : ℕ) (x : Fin s → Word k) :=
  let h := bits B
  let v := StoredBias.invert h B
  v.2 + ∑ i, (StoredBias.encode h v.1 (x i).val).2

theorem columns (b k B : ℕ) (m q : Fin t → ℕ)
    (x : Fin t → Fin s → Word k) (u g : Fin t → Fin s → ℕ) (last : Fin s → Word k) :
    (∑ j, turnColumns b k B (m j) (q j) (x j) (u j) (g j)) + compactColumns B last =
      t*(commonFee b k+s*(productCost b+valueFee b k)) + (bits B+s*(bits B+1)) := by
  simp only [turn_columns,compactColumns,StoredBias.invert_spec (lt_two_pow B),
    StoredBias.encode,increment_cost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul]

end DyadicRank.StoredFinish
