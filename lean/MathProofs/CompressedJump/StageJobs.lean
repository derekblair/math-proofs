import MathProofs.CompressedJump.LoopJobs

/-! # Phase-entry comparisons and the cached active set -/
namespace CompressedJump.Scheduler.Fast.RAM
open Batch Bulk
variable {α β : Type*}

open Plan Op

def edgeRead := block [test,branch,read] ▷ relation ▷ block [branch]
def entryPlan (n : Nat) :=
  tournament n (edgeRead ▷ edgeRead ▷ compareValues ▷ block [test,test,logic,logic]) ▷
  block [test,branch,read] ▷ lengthOf n ▷
  block [test,branch,read,cast,test,branch,mul,add] ▷ cons ▷ outputFactor ▷
  payBase 1 ▷ block [branch]
def activePlan (q : Nat) := select q
  (block [read,test] ▷ pass q (relation ▷ block [logic,read,test,logic,branch]) ▷ block [logic])

variable [PartialOrder α] [DecidableEq α] [DecidableLE α]
    (s : Data α) (q : Nat) (A : List α) (p : Option α) (r : α → Int)

def stageJob : Job (Code α) :=
  let check := entryPlan A.length
  match best (compareEntry s r p) A with
  | none => ⟨[],check⟩
  | some a =>
    if A.length = 1 then ⟨[([a],(r a).toNat)],check⟩
    else if r a = 1 then ⟨[([a],1)],check⟩
    else
      let t := loopJob s A (ticks q) (debitBase 1 r [a]) a .fast
      ⟨([a],1) :: t.val,check ▷ t.plan⟩

theorem stage_val : (stageJob s q A p r).val = stage s q A p r := by
  cases e : best (compareEntry s r p) A with
  | none => simp only [stageJob,stage,e]
  | some a =>
    simp only [stageJob,stage,e]
    split
    · rfl
    split
    · rfl
    · rw [loop_val]

def phaseRate (q : Nat) := (q+1)*rate q

theorem phase_ge (q : Nat) : (q+1)*(q+1) ≤ phaseRate q :=
  Nat.mul_le_mul_left _ (rate_ge _)

theorem stage_cost (size : A.length ≤ q) :
    (stageJob s q A p r).work ≤ 6600*phaseRate q := by
  have overhead : cost (entryPlan A.length) ≤ 100*rate q := by
    have := rate_ge q
    simp only [entryPlan,edgeRead,relation,tournament,compareValues,heightRead,lengthOf,
      outputFactor,cons,payBase,update,cost,pass_cost,List.length_cons,List.length_nil];omega
  have h : cost (entryPlan A.length) + (2 + ticks q * (800*rate q)) ≤ 6600*phaseRate q := by
    have eq : ticks q * (800*rate q) = 6400 * phaseRate q := by unfold ticks phaseRate;grind
    have le : rate q ≤ phaseRate q := Nat.le_mul_of_pos_left _ (by omega)
    rw [eq];have := rate_ge q;omega
  have small := (Nat.le_add_right (cost (entryPlan A.length)) _).trans h
  by_cases emp : A = []
  · subst A;exact small
  have pos := List.length_pos_iff.mpr emp
  simp only [stageJob]
  split
  · exact small
  split
  · exact small
  split
  · exact small
  · exact (Nat.add_le_add_left (loop_cost s A size pos _ _ _ _) _).trans h

theorem active_cost : cost (activePlan q) ≤ 40*phaseRate q := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (phase_ge q))
  simp only [activePlan,select,relation,cons,cost,pass_cost,List.length_cons,List.length_nil]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [Nat.mul_assoc 40 q q]
  omega

end CompressedJump.Scheduler.Fast.RAM
