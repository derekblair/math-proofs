import MathProofs.DyadicRank.MomentChoiceTable
import MathProofs.DyadicRank.MomentLocalRank
import MathProofs.DyadicRank.MomentTailMaximum

/-! Count the walks from degrees, with repeats removed. All entries
are at most this count. Even the products before truncation have a
digit bound linear in the role count and in the digits of the order. -/
noncomputable section
namespace DyadicRank.MomentChoice
open Batch (bits bits_mono)
open MomentWidth (sum_digits mul_digits succ_digits)
open Route (Input)
open Sieve.Pinned (walks)
open Finset
variable {n k a b x y : ℕ}

theorem walks_bound (N : Input n) : walks N ≤ n*n*n := by
  obtain ⟨hw,ha⟩ := MomentTail.by_degree N (d := n)
    (fun z => by simpa only [Fintype.card_fin] using card_le_univ (N z).toFinset)
  exact hw.trans (Nat.mul_le_mul_right _ ha)

theorem walks_digits (N : Input n) : bits (walks N) ≤ 3*bits n :=
  (bits_mono (walks_bound N)).trans ((mul_digits (Batch.bits_mul n n)
    (le_refl (bits n))).trans_eq (by ring))

theorem entry_le (t k : ℕ) (P : MomentKey.Plan n) (ha : a ≤ k) :
    (table k t P)[a]! ≤ t := by
  cases P with
  | tip s =>
    rw [table,getElem!_pos _ _ (by simpa using Nat.lt_succ_of_le ha)]
    simpa using min_le_left t 1
  | fork D S l r =>
    simp only [table]
    rw [read_row _ ha]
    exact min_le_left _ _

def width (h k : ℕ) := (1+k*(h+1)) + (3*h+3*h)

theorem key_bound (S : Finset (MomentKey.Key n)) : S.card ≤ n+1 := by
  simpa [MomentKey.Key] using card_le_univ S

theorem product_digits (N : Input n) (ha : a ≤ k) (hb : b ≤ n+1)
    (hx : x ≤ walks N) (hy : y ≤ walks N) :
    bits (b ^ MomentTrace.extra (a-1) * (x+y)) ≤ width (bits n) k := by
  have he : MomentTrace.extra (a-1) ≤ k := by unfold MomentTrace.extra; split <;> omega
  have hw := walks_digits N
  exact mul_digits ((MomentLocal.power_bits _ _).trans (Nat.add_le_add_left
    (Nat.mul_le_mul he ((bits_mono hb).trans (succ_digits _))) _))
    (sum_digits ((bits_mono hx).trans hw) ((bits_mono hy).trans hw))

end DyadicRank.MomentChoice
