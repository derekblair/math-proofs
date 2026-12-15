import MathProofs.ATSPCore.Prices

/-! Count both the recursive word calls and the subset-generator calls.
Measure simultaneous recursion frames by sequential evaluation, where a
completed child leaves only its scalar result for the next child. -/
namespace ATSPCore.Stream

def chooseDepth : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _+1 => 1
  | n+1, k+1 => if k ≤ n then 1 + max (chooseDepth n (k+1)) (chooseDepth n k) else 1

lemma choose_depth (n k : ℕ) : chooseDepth n k ≤ n+1 := by
  induction n generalizing k with
  | zero => cases k <;> simp [chooseDepth]
  | succ n ih =>
    cases k with
    | zero => simp [chooseDepth]
    | succ k =>
      rw [chooseDepth]
      have := ih k
      have := ih (k+1)
      split <;> omega

def wordDepth : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, q => 1 + chooseDepth q (q/2) + max (wordDepth k (q/2)) (wordDepth k (q-q/2))

theorem word_depth (k q : ℕ) : wordDepth k q ≤ 1 + k*(q+2) := by
  induction k generalizing q with
  | zero => simp [wordDepth]
  | succ k ih =>
    have half (r : ℕ) (hr : r ≤ q) : wordDepth k r ≤ 1 + k*(q+2) :=
      (ih r).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hr _)) _)
    have := half (q/2) (by omega)
    have := half (q-q/2) (by omega)
    have := choose_depth q (q/2)
    rw [wordDepth,Nat.succ_mul]
    omega

/-- A full traversal, including pruned subset branches. -/
def events (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, q => 1 + nodes q (q/2) +
      q.choose (q/2) * B * (events B k (q/2) + events B k (q-q/2))

theorem events_bound {B n : ℕ} (hb : 1 ≤ B) (k q : ℕ) (h : q ≤ n) :
    events B k q + 2*n ≤ (2+2*n) * Word.calls B k q := by
  induction k generalizing q with
  | zero => simp [events,Word.calls]
  | succ k ih =>
    let m := q.choose (q/2) * B
    let a := q/2
    let b := q-q/2
    have aa := ih a (by unfold a; omega)
    have bb := ih b (by unfold b; omega)
    have le : q.choose (q/2) ≤ m := le_mul_of_one_le_right (by omega) hb
    have small := (nodes_bound q (q/2)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) le) 1)
    have both := Nat.mul_le_mul_left m (Nat.add_le_add aa bb)
    rw [events,Word.calls]
    change 1 + nodes q (q/2) + m * (events B k a + events B k b) + 2*n ≤
      (2+2*n) * (1 + m * (Word.calls B k a + Word.calls B k b))
    linarith only [both,small,Nat.zero_le (n*m)]

theorem traversal_bound {B : ℕ} (hb : 1 ≤ B) (k q : ℕ) :
    events B k q ≤ (2+2*q) * (4^q * (1+4*B)^k) :=
  (Nat.le_add_right _ (2*q)).trans ((events_bound hb k q le_rfl).trans
    (Nat.mul_le_mul_left _ (Word.calls_bound ..)))

end ATSPCore.Stream
