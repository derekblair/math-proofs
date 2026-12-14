import MathProofs.CompressedJump.MoveJobs

/-! # Replay every scheduler tick and its charged plan together -/
namespace CompressedJump.Scheduler.Fast.RAM
open Batch Bulk
variable {α β : Type*}

open Plan Op

def testTick (n : Nat) :=
  block [test,branch,sub] ▷ nextLetter n ▷ block [read,test,branch] ▷ literal

def outputFactor := block [alloc,write,write] ▷ cons

def continueTick (n : Nat) :=
  block [read,read,read] ▷ payBase n ▷ exitBase n ▷
  block [test,branch,read,branch] ▷ outputFactor

variable [DecidableEq α] (s : Data α) (A : List α)

def loopJob : Nat → (α → Int) → α → Mode → Job (Code α)
  | 0, _, _, _ => ⟨[],block [test,branch]⟩
  | n+1, r, x, state =>
    let a := (next s A r x).getD x
    let check := testTick A.length
    if r a = 1 then ⟨[([a],1)],check ▷ outputFactor⟩
    else
      let move := moveJob s A r x a state
      let m := move.val
      let tail := loopJob n (m.pay r) (m.exit x) m.mode
      ⟨(m.base,m.times) :: tail.val,check ▷ move.plan ▷ continueTick m.base.length ▷ tail.plan⟩

theorem loop_val (fuel : Nat) (r : α → Int) (x : α) (state : Mode) :
    (loopJob s A fuel r x state).val = loop s A fuel r x state := by
  induction fuel generalizing r x state with
  | zero => rfl
  | succ n ih =>
    simp only [loopJob,loop]
    split
    · rfl
    · rw [ih];rfl

theorem rate_ge (q : Nat) : q+1 ≤ rate q := by
  simpa [rate] using Nat.mul_le_mul_left (q+1) (log_pos q)

theorem loop_cost {q : Nat} (size : A.length ≤ q) (pos : 0 < A.length)
    (fuel : Nat) (r : α → Int) (x : α) (state : Mode) :
    (loopJob s A fuel r x state).work ≤ 2 + fuel*(800*rate q) := by
  have small := rate_ge q
  have overhead : cost (testTick A.length) ≤ 80*rate q := by
    simp only [testTick,nextLetter,eraseOne,tournament,compareValues,heightRead,relation,
      cons,literal,makeMove,cost,pass_cost,List.length_cons,List.length_nil];omega
  induction fuel generalizing r x state with
  | zero => exact le_of_eq (by simp [Job.work,loopJob])
  | succ n ih =>
    let a := (next s A r x).getD x
    let move := moveJob s A r x a state
    have charge : cost move.plan ≤ 600*rate q := move_cost _ _ _ _ _ _ size
    have len : move.val.base.length ≤ 2*A.length := step_width _ _ _ _ _ _ pos
    have more : cost (continueTick move.val.base.length) ≤ 100*rate q := by
      simp only [continueTick,payBase,exitBase,update,outputFactor,cons,cost,pass_cost,
        List.length_cons,List.length_nil];omega
    have tail := ih (move.val.pay r) (move.val.exit x) move.val.mode
    unfold Job.work at tail ⊢
    rw [loopJob,Nat.succ_mul]
    dsimp only
    split
    · simp only [cost,outputFactor,cons,List.length_cons,List.length_nil];omega
    · change cost (testTick A.length ▷ move.plan ▷ continueTick move.val.base.length ▷
        (loopJob s A n (move.val.pay r) (move.val.exit x) move.val.mode).plan) ≤ _
      simp only [cost];omega

end CompressedJump.Scheduler.Fast.RAM
