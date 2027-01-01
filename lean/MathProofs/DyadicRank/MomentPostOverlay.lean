import MathProofs.DyadicRank.MomentPostSurvey

/-! The postorder stack fits entirely inside the eventual signed
answer. This holds at all positive middle arities, even at order zero. -/
noncomputable section
namespace DyadicRank.MomentPost
open Batch (bits)
open Cache.Slots.Deferred.Direct (outputBits)
open MomentWire (answerBits)
open Sieve.Pinned (walks)
open Route (Input)
variable {n M p : ℕ}

theorem depth_growth (d : ℕ) : 3*(d+1) ≤ 2*(2^d+1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    cases d with
    | zero => decide
    | succ m =>
      have ht : 2 ≤ (2:ℕ)^m.succ := by
        simpa only [pow_one] using
          Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m.succ by omega)
      rw [pow_succ 2 m.succ]
      omega

theorem depth_bound (o : Order (Fin n)) : 3*depth o ≤ 2*n := by
  rw [depth,Arena.length_eq]
  by_cases h : 1 < n
  · have ht := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have hc := depth_growth (Nat.clog 2 n).pred
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) h)]
    exact hc.trans (Nat.mul_le_mul_left 2 ht)
  · have ht : Nat.clog 2 n ≤ 0 := Nat.clog_le_of_le_pow (by rw [pow_zero]; omega)
    omega

theorem fields_le (o : Order (Fin n)) (p : ℕ) :
    depth o * (2+p+1) ≤ (2+p)*n := by
  have hd := depth_bound o
  have hx := Nat.mul_le_mul_left p (show depth o ≤ n by omega)
  rw [Nat.mul_comm (depth o),Nat.add_mul,Nat.add_mul,Nat.add_mul 2 p n]
  omega

theorem digits_le (G : Input n) (hm : 1 ≤ M) (hp : 0 < p) :
    bits (walks G) ≤ outputBits n M p := by
  apply Batch.bits_mono (y := WordSieve.bound n M p)
  refine (MomentChoice.walks_bound G).trans ?_
  by_cases hn : n = 0
  · rw [hn,zero_mul,zero_mul]
    exact Nat.zero_le _
  calc
    n*n*n = n^3 := by ring
    _ ≤ n^(2+p) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hm) _

theorem overlay (o : Order (Fin n)) (G : Input n) (hm : 1 ≤ M) (hp : 0 < p) :
    space o G p ≤ answerBits n M p := by
  rw [space,block,MomentTwin.counted,span,← Nat.mul_assoc]
  exact Nat.mul_le_mul (fields_le o p) ((digits_le G hm hp).trans (Nat.le_succ _))

end DyadicRank.MomentPost
