import HasseEntryScale

/-! Live observations inside the previously compressed width builder.
The same label begins every row, including the final empty test. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open Reg Layout
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {L : Type} {P : Program Reg L}

def squareLoop : Flow Reg := .loop (timesCode b save) (copyAll c d tmp)

private theorem square_row (site : Site P squareLoop)
    (u : Context) (G : ℕ) (test : ℕ → Bool) (m i : ℕ) (lt : i < m*(u.n+1)) :
    Trace P (some site.beginAt) (squareState u G test m i)
      (some site.beginAt) (squareState u G test m (i+1)) (2*(m*(u.n+1))+3) := by
  let x := m*(u.n+1)
  let s := squareState u G test m i
  let t := Function.update (Function.update s b (unary (x-(i+1)))) save (unary (i+1))
  have left : s b = true :: unary (x-(i+1)) := by
    change unary (x-i) = _
    rw [show x-i = x-(i+1)+1 by dsimp [x]; omega, unary_succ]
  have go : execute (timesCode b save) s = (some true, t) := by
    simp only [timesCode, execute, left, List.head?_cons, List.tail_cons,
      Function.update_of_ne (by decide : save ≠ b), show s save = unary i from rfl,
      show true :: unary i = unary (i+1) from (unary_succ i).symm, t]
  have body := copyU_exact (X := c) (Y := d) (T := tmp) (s := t) (by decide)
    (x := x) (y := x*i) (v := x*(i+1)) rfl rfl rfl (by ring)
  have done : Function.update t d (unary (x*(i+1))) = squareState u G test m (i+1) := by
    funext k
    cases k <;> rfl
  exact (site.repeatStep go).append ((body.congr done rfl).trace site.loopBody.placed)

theorem square_rows (site : Site P squareLoop)
    (u : Context) (G : ℕ) (test : ℕ → Bool) (m i : ℕ) (le : i ≤ m*(u.n+1)) :
    Trace P (some site.beginAt) (squareState u G test m 0)
      (some site.beginAt) (squareState u G test m i) (i*(2*(m*(u.n+1))+3)) := by
  induction i with
  | zero => rw [Nat.zero_mul]; exact .refl
  | succ i ih =>
    rw [Nat.succ_mul, Nat.add_comm (i * _)]
    exact (ih (by omega)).append (square_row site u G test m i le)

def squareTicks (m n i : ℕ) := widthSetupTicks m n + i*(2*(m*(n+1))+3)

theorem width_rows (site : Site P finishWidth)
    (u : Context) (G : ℕ) (test : ℕ → Bool) (m i : ℕ) (le : i ≤ m*(u.n+1)) :
    ∃ l, Trace P (some site.beginAt) (scaled u G test m)
      (some l) (squareState u G test m i) (squareTicks m u.n i) := by
  -- After the square come the cube, three doublings and five drains.
  let block := site.left.left.left.left.left.left.left.left.left
  have setup := (width_setup u G test m).trace block.left.placed
  have rows := square_rows block.right.left u G test m i le
  rw [squareTicks, Nat.add_comm]
  exact ⟨_, setup.append rows⟩

end HasseCounting.Stack.SampleSweep.Segment
