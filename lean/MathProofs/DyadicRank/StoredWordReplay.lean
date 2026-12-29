import MathProofs.DyadicRank.StoredWordCorrect
import MathProofs.DyadicRank.StoredWordTree

/-! Replay consumes normalized words directly. It performs no
reciprocals and need not know whether a column was skipped. -/
noncomputable section
namespace DyadicRank.StoredWord
open StoredPivot (Step)
variable {I J : Type} [Fintype I] {b q : ℕ} [Fact q.Prime]

def replay (b q : ℕ) (A : Matrix I J ℕ) (v : J → ℕ) :
    List (Step I J ℕ) → (I → ℕ) → (I → ℕ) × ℕ
  | [], c => (c,0)
  | e::es, c =>
    let a := correct b q A v c e.col e.norm
    let t := replay b q A v es a.1
    (t.1,a.2+t.2)

theorem replay_spec (hq : q ≤ 2^b) (A : Matrix I J (ZMod q)) (v : J → ZMod q)
    (w : List (Step I J (ZMod q))) (c : I → ZMod q) :
    replay b q (Bits.words A) (digits v) (w.map record) (digits c) =
      (digits (StoredPivot.replay A v w c),w.length * correction b (Fintype.card I)) := by
  induction w generalizing c with
  | nil => simp only [List.map_nil,replay,StoredPivot.replay,List.length_nil,zero_mul]
  | cons e es ih =>
    simp only [List.map_cons,replay,record,correct_spec hq,ih,StoredPivot.replay,
      List.length_cons,Nat.succ_mul]
    rw [add_comm]

theorem correction_le (b d : ℕ) : correction b d ≤ (5*d+2)*rate b := by
  have h := Nat.mul_le_mul_left d (mac_le b)
  refine (Nat.add_le_add (Nat.add_le_add h (add_le b)) h).trans ?_
  rw [show d*rate b+rate b+d*rate b = (d+1+d)*rate b by ring]
  exact Nat.mul_le_mul_right _ (by omega)

theorem rows_le (b m d l : ℕ) :
    m*(l*correction b d) ≤ m*(d+l*(5*d+2))*rate b := by
  rw [mul_assoc,add_mul,mul_assoc l]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left l (correction_le b d)).trans
    (Nat.le_add_left _ _))

end DyadicRank.StoredWord
