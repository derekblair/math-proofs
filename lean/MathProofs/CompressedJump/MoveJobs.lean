import MathProofs.CompressedJump.TableCost

/-! # Scheduled high groups, guarded divisions and base updates -/
namespace CompressedJump.Scheduler.Fast.RAM
open Batch Bulk
variable {α β : Type*}

open Plan Op

def heightRead := block [read,read,cast,add]
def compareValues := heightRead ▷ heightRead ▷ block [test,test] ▷ relation ▷ block [logic,logic]
def atHeight := block [read,test] ▷ heightRead ▷ block [test,logic]
def compareTies := atHeight ▷ atHeight ▷ relation ▷ block [logic,logic,logic]
def maximum (n : Nat) := pass n (heightRead ▷ block [cast,test,branch,write])
def eraseOne (n : Nat) := pass n (block [test,branch] ▷ cons)
def nextLetter (n : Nat) := eraseOne n ▷ tournament n compareValues ▷ block [test,branch,read]
def roundLimit (n : Nat) :=
  pass n (heightRead ▷ block [test,branch,read,sub,cast,test,branch,write])
def swapFirst := block [test,branch,read,read,test,branch,read,read,test,branch] ▷ cons ▷ cons
def makeMove := block [alloc,write,write,write]
def literal := cons ▷ makeMove

/-- The equality check reads both lists. Neither stop nor equality
is treated as a constant-time operation on words. -/
def tiedPlan (n : Nat) :=
  roundLimit n ▷ block [test,branch] ▷ literal ▷ swapFirst ▷ exitBase n ▷ swapFirst ▷
  pass n (block [test,branch,read,read,test,branch]) ▷ block [test,branch] ▷ makeMove

/-- Divide by m and m-1 only on their positive branches. A zero
divisor in the total natural-number specification returns zero.
Both division slots are reserved even when bypassed. -/
def pairedLimit (n : Nat) :=
  lengthOf n ▷ roundLimit n ▷
  block [read,sub,cast,test,branch,div] ▷ heightRead ▷
  block [sub,cast,test,branch,test,branch,sub,sub,cast,sub,div,add,test,branch,test,branch]
def weavePlan (n : Nat) := pass n (cons ▷ cons ▷ cons ▷ cons)
def leaderPlan (n : Nat) :=
  block [test,test,logic,branch] ▷ literal ▷ eraseOne n ▷ pairedLimit n ▷
  block [test,branch] ▷ literal ▷ weavePlan n ▷ makeMove

variable (s : Data α) (A : List α) (r : α → Int)

def topJob : Job (List α) :=
  let H := high s A r
  let t := sort (cmp s r H) compareTies (A.filter (atLevel s r H))
  ⟨t.val,maximum A.length ▷ select A.length atHeight ▷ t.plan⟩

theorem top_cost {q : Nat} (m : A.length ≤ q) : (topJob s A r).work ≤ 160*rate q := by
  have b := sort_bound (cmp s r (high s A r)) compareTies
    (A.filter (atLevel s r (high s A r))) ((List.length_filter_le ..).trans m)
    (log_bounds q).1 (show cost compareTies ≤ 21 from le_rfl)
  have smaller := Nat.mul_le_mul_left q (log_pos q)
  rw [Nat.mul_one] at smaller
  unfold Job.work at b ⊢
  simp only [topJob,cost,maximum,select,atHeight,heightRead,cons,
    pass_cost,List.length_cons,List.length_nil,rate,Nat.add_mul,Nat.one_mul]
  rw [← Nat.mul_assoc] at b
  have := log_pos q
  omega

variable [DecidableEq α] (x y : α) (mode : Mode)

/-- For a single leader we reserve a competitor sort even when the
entry is blocked or the near mode suppresses pairing. -/
def moveJob : Job (Move α) :=
  let n := A.length
  let t := topJob s A r
  let branchPlan := match t.val with
    | [d] => leaderPlan n ▷ (topJob s (A.erase d) r).plan
    | _ => tiedPlan n
  ⟨step s A r x y mode,
    block [test,branch] ▷ literal ▷ t.plan ▷ block [test,branch,read,read,test,branch] ▷
      branchPlan⟩

theorem move_cost {q : Nat} (size : A.length ≤ q) :
    (moveJob s A r x y mode).work ≤ 600*rate q := by
  have g := top_cost s A r size
  have small := Nat.mul_le_mul_left (q+1) (log_pos q)
  rw [Nat.mul_one] at small
  change q+1 ≤ rate q at small
  unfold Job.work at g ⊢
  simp only [moveJob,cost,literal,makeMove,cons,List.length_cons,List.length_nil]
  split
  · next d _ =>
    have b := top_cost s (A.erase d) r ((List.length_erase_le ..).trans size)
    unfold Job.work at b
    simp only [leaderPlan,pairedLimit,lengthOf,roundLimit,weavePlan,eraseOne,heightRead,
      literal,makeMove,cons,cost,pass_cost,List.length_cons,List.length_nil]
    omega
  · simp only [tiedPlan,roundLimit,heightRead,exitBase,swapFirst,literal,makeMove,
      cons,cost,pass_cost,List.length_cons,List.length_nil]
    omega

end CompressedJump.Scheduler.Fast.RAM
