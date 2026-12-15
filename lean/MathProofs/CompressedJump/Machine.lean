import MathProofs.CompressedJump.FastGeneration

/-! # Unit-cost indexed machine and elementary instruction schedules -/
namespace CompressedJump.Scheduler.Fast.RAM
open Batch Bulk
variable {α β : Type*}

/-- A read or write addresses one indexed slot (a field, a successor
pointer or a table entry). A pair table uses a row read and a cell
read. A control instruction includes either a branch or a transfer.
Lists can share tails. The schedule pads short paths with idle slots. -/
inductive Op where
  | read | write | test | branch | add | sub | mul | div | logic | cast | alloc
  deriving Repr, DecidableEq

/-- A sequential trace with run lengths. Repetition denotes repeated
*work*, never a unit-cost operation on a whole vector. -/
inductive Plan where
  | block (instructions : List Op)
  | seq (first second : Plan)
  | repeatFor (n : Nat) (body : Plan)
  deriving Repr

infixr:65 " ▷ " => Plan.seq

open Plan Op

@[simp] def cost : Plan → Nat
  | block ops => ops.length
  | seq p q => cost p + cost q
  | repeatFor n p => n * cost p

structure Job (α : Type*) where
  val : α
  plan : Plan

def Job.work (j : Job α) := cost j.plan

/-- One pass includes the end test and return. Per cell, test and
branch, read the head and next pointer and transfer to the next
iteration. Body operations are additional. -/
def pass (n : Nat) (body : Plan) :=
  block [test,branch] ▷ repeatFor n (block [test,branch,read,read,branch] ▷ body)

def cons := block [alloc,write,write]
def copyList (n : Nat) := pass n cons
def lengthOf (n : Nat) := pass n (block [add])
def select (n : Nat) (pred : Plan) := pass n (pred ▷ block [branch] ▷ cons)
def tournament (n : Nat) (cmp : Plan) :=
  pass n (block [test,branch,read] ▷ cmp ▷ block [branch,write])
def update := block [read,cast,sub,write]
def payBase (n : Nat) := pass n update
def exitBase (n : Nat) := pass n (block [write])

@[simp] theorem pass_cost (n : Nat) (p : Plan) : cost (pass n p) = 2+n*(5+cost p) := rfl

theorem pass_le {n q : Nat} (h : n ≤ q) {p : Plan} {k : Nat} (small : cost p ≤ k) :
    cost (pass n p) ≤ 2+q*(5+k) := by
  rw [pass_cost]
  exact Nat.add_le_add_left (Nat.mul_le_mul h (Nat.add_le_add_left small _)) _

/-- A merge reads both heads, executes a comparator, branches,
copies one cell, advances one cursor, and recurs. The remainder
can be shared. -/
def mergePlan (cmp : Plan) (le : α → α → Bool) : List α → List α → Plan
  | [], _ | _, [] => block [test,branch,test,branch]
  | a :: u, b :: v =>
    block [test,branch,test,branch,read,read] ▷ cmp ▷
    block [branch,read] ▷ cons ▷ block [branch] ▷
    if le a b then mergePlan cmp le u (b :: v) else mergePlan cmp le (a :: u) v

theorem merge_cost (p : Plan) (le : α → α → Bool) (u v : List α) :
    cost (mergePlan p le u v) ≤ 4 + (u.length + v.length)*(12+cost p) := by
  induction u generalizing v with
  | nil => rw [mergePlan];exact Nat.le_add_right ..
  | cons a u ih =>
    induction v with
    | nil => rw [mergePlan] <;> first | exact Nat.le_add_right .. | simp
    | cons b v jh =>
      have left := ih (b :: v)
      simp only [mergePlan,cost,cons,List.length_cons,List.length_nil] at left jh ⊢
      simp only [Nat.add_mul,Nat.one_mul] at left jh ⊢
      split
      · omega
      · omega

open List.MergeSort.Internal

/-- Charge the same halves and comparisons as the logical merge sort.
Count length and allow a pass copying both halves at every split. -/
def sortPlan (cmp : Plan) (le : α → α → Bool) : List α → Plan
  | [] | [_] => block [test,branch,test,branch]
  | a :: b :: xs =>
    let lr := splitInTwo ⟨a :: b :: xs,rfl⟩
    have := by simpa using lr.2.2
    have := by simpa using lr.1.2
    block [test,branch,test,branch] ▷ lengthOf (xs.length+2) ▷
      block [add,div] ▷ pass (xs.length+2) (block [test,branch,sub] ▷ cons) ▷
      block [branch] ▷ sortPlan cmp le lr.1 ▷ block [branch] ▷ sortPlan cmp le lr.2 ▷
      block [branch] ▷ mergePlan cmp le (lr.1.val.mergeSort le) (lr.2.val.mergeSort le)
termination_by xs => xs.length

def sort (le : α → α → Bool) (cmp : Plan) (xs : List α) : Job (List α) :=
  ⟨xs.mergeSort le, sortPlan cmp le xs⟩

end CompressedJump.Scheduler.Fast.RAM
