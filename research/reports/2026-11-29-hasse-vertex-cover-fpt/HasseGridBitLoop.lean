import HasseGridBitCount
import HasseGridPacking

/-! Store exactly the d+1 current differences. Advancing the row takes
one addition per difference, with no recomputation of earlier rows.
A block is counted before the update. -/
namespace HasseCounting.Stack.Minor.ParallelBits
open Packing
set_option maxHeartbeats 1400000

def window (r : ℕ → ℤ) (a : ℕ) : ℕ → List ℤ
  | 0 => []
  | n+1 => r a :: window r (a+1) n

def update : List ℤ → List ℤ
  | [] => []
  | x :: xs => (x + xs.headD 0) :: update xs

private theorem shift (r : ℕ → ℤ) (a m : ℕ) :
    update (window r a (m+1)) = window (advance (a+m) r) a (m+1) := by
  induction m generalizing a with
  | zero => simp [window, update, advance]
  | succ m ih =>
    have atHead : advance (a+(m+1)) r a = r a + r (a+1) := by
      rw [advance, ite_eq_left (by omega)]
    have step := ih (a+1)
    rw [show a+1+m = a+(m+1) by omega] at step
    rw [window, update, step]
    conv_rhs => rw [window, atHead]
    rfl

def loop (words : ℕ) : ℕ → List ℤ → ℕ → ℕ
  | 0, _, acc => acc
  | n+1, row, acc =>
    loop words n (update row) (acc + count words (row.headD 0).toNat)

theorem loop_eq (words d n : ℕ) (r : ℕ → ℤ) (acc : ℕ) :
    loop words n (window r 0 (d+1)) acc = acc + countBlocks d n r := by
  induction n generalizing r acc with
  | zero => simp [loop, countBlocks]
  | succ n ih =>
    rw [loop, shift, Nat.zero_add, ih, count_eq, countBlocks, Nat.add_assoc] <;> rfl

/-- The width parameter is only a performance hint. Missing high bits
or a possible overflow of the sum trigger an exact scalar count. -/
def run (w B d n : ℕ) (r : ℕ → ℤ) :=
  loop ((w*B+31)/32) n (window r 0 (d+1)) 0

theorem run_eq (w B d n : ℕ) (r : ℕ → ℤ) : run w B d n r = countBlocks d n r := by
  rw [run, loop_eq, Nat.zero_add]

end HasseCounting.Stack.Minor.ParallelBits
