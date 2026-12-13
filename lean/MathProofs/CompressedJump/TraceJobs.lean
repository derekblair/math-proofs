import MathProofs.CompressedJump.StageJobs

/-! # All stages and every compressed factor traversal -/
namespace CompressedJump.Scheduler.Fast.RAM
open Batch Bulk
variable {α β : Type*}

open Plan Op

/-- Factor destructuring loads the base pointer and exponent.
The handler receives the actual base width, never the exponent. -/
def visit (body : Nat → Plan) : Code α → Plan
  | [] => block [test,branch]
  | (w,_) :: c =>
    block [test,branch,read,read,read,read,branch] ▷ body w.length ▷ visit body c

theorem visit_bound (body : Nat → Plan) {c : Code α} {m k : Nat}
    (size : Narrow m c) (le : ∀ n ≤ m, cost (body n) ≤ k) :
    cost (visit body c) ≤ 2 + c.length * (7+k) := by
  induction c with
  | nil => simp [visit]
  | cons b c ih =>
    obtain ⟨w,i⟩ := b
    obtain ⟨len,t⟩ := narrow_cons.mp size
    have b := le _ len
    specialize ih t
    change cost (body w.length) ≤ k at b
    simp only [visit,cost,List.length_cons,List.length_nil,Nat.succ_mul]
    omega

def payAndExit (n : Nat) := payBase n ▷ block [test,branch] ▷ exitBase n

def advancePlan (c : Code α) :=
  visit payAndExit c ▷ copyList c.length ▷ block [branch]

theorem advance_cost {c : Code α} {q : Nat} (size : Narrow (2*q) c)
    (len : c.length ≤ ticks q+1) : cost (advancePlan c) ≤ 500 * phaseRate q := by
  have h := visit_bound payAndExit size (k := 6+30*q) (by
    intro n le
    simp only [payAndExit,payBase,exitBase,update,cost,pass_cost,List.length_cons,List.length_nil]
    omega)
  have l := h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)
  have e : 2 + (ticks q+1)*(7+(6+30*q)) = 119 + 374*q + 240*(q*q) := by unfold ticks;grind
  have t : (q+1)*(q+1) = q*q+2*q+1 := by grind
  rw [e] at l
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (phase_ge q))
  unfold ticks at len
  simp only [advancePlan,copyList,cons,cost,pass_cost,List.length_cons,List.length_nil,t];omega

variable [PartialOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
    (s : Data α) (types : List α)

def stagesJob : Nat → Option α → (α → Int) → Job (Code α)
  | 0, _, _ => ⟨[],block [test,branch]⟩
  | n+1, p, r =>
    let A := types.filter (active types r)
    let j := stageJob s types.length A p r
    let t := stagesJob n (exitAll p j.val) (payAll r j.val)
    ⟨j.val ++ t.val,
      block [test,branch,sub] ▷ activePlan types.length ▷ j.plan ▷ advancePlan j.val ▷ t.plan⟩

theorem stages_val (n : Nat) (p : Option α) (r : α → Int) :
    (stagesJob s types n p r).val = stages s types n p r := by
  induction n generalizing p r with
  | zero => rfl
  | succ n ih => simp only [stagesJob,stages,ih,stage_val]

theorem stages_cost (n : Nat) (p : Option α) (r : α → Int) :
    (stagesJob s types n p r).work ≤ 2 + n*(7200*phaseRate types.length) := by
  induction n generalizing p r with
  | zero => simp [stagesJob,Job.work]
  | succ n ih =>
    let A := types.filter (active types r)
    let j := stageJob s types.length A p r
    have small : A.length ≤ types.length := List.length_filter_le ..
    have val : j.val = stage s types.length A p r := stage_val ..
    have pay : cost (advancePlan j.val) ≤ 500 * phaseRate types.length := by
      rw [val]
      exact advance_cost (stage_size _ small _ _).1 (stage_size _ small _ _).2
    have charged : cost j.plan ≤ 6600*phaseRate types.length := stage_cost _ _ _ _ _ small
    have act := active_cost types.length
    have pos := phase_ge types.length
    have : 0 < (types.length+1)*(types.length+1) := Nat.mul_pos (by omega) (by omega)
    specialize ih (exitAll p j.val) (payAll r j.val)
    unfold Job.work at ih ⊢
    rw [stagesJob,Nat.succ_mul]
    change cost (block [test,branch,sub] ▷ activePlan types.length ▷ j.plan ▷
      advancePlan j.val ▷ (stagesJob s types n (exitAll p j.val) (payAll r j.val)).plan) ≤ _
    simp only [cost,List.length_cons,List.length_nil];omega

end CompressedJump.Scheduler.Fast.RAM
