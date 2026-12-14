import MathProofs.CompressedJump.TraceJobs

/-! # The complete schedule for generating and scoring the flat powers -/
namespace CompressedJump.Scheduler.Fast.RAM
open Batch Bulk
variable {α β : Type*}

open Plan Op

def scoreBase (n : Nat) := pass n (edgeRead ▷ block [add])
def scoreFactor (n : Nat) :=
  block [test,branch,sub] ▷ exitBase n ▷ scoreBase n ▷ scoreBase n ▷ block [mul,add,add]

/-- One pass to discard empty bases and one to compute the score.
A repeated word needs its first score, its cyclic score and its exit. -/
def finishPlan (c : Code α) :=
  select c.length (block [read,test,logic]) ▷ visit scoreFactor (trim c) ▷ block [alloc,write,write]

theorem finish_cost {q : Nat} {c : Code α} (size : Narrow (2*q) c)
    (len : c.length ≤ (ticks q+1)*q) : cost (finishPlan c) ≤ 1100 * cube q := by
  have w : Narrow (2*q) (trim c) := fun _ m => size _ (List.mem_filter.mp m).1
  have l : (trim c).length ≤ (ticks q+1)*q := (List.length_filter_le ..).trans len
  have h := visit_bound scoreFactor w (k := 12+60*q) (by
    intro n le
    simp only [scoreFactor,scoreBase,exitBase,edgeRead,relation,pass_cost,
      cost,List.length_cons,List.length_nil];omega)
  have big := h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _)
  have e : 2+(ticks q+1)*q*(7+(12+60*q)) =
      2+171*q+692*(q*q)+480*(q*q*q) := by unfold ticks;grind
  have t : (ticks q+1)*q = 8*(q*q)+9*q := by unfold ticks;grind
  rw [e] at big
  rw [t] at len
  simp only [finishPlan,select,cons,cost,pass_cost,List.length_cons,List.length_nil,cube_expand]
  omega

def bound (q : Nat) := 10000 * (cube q * logSteps q)

variable [PartialOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
    (types : List α) (L : α → Nat)

/-- The output is the code and the optimum. Tables have dense
representations, and the residual array is local to a stage. Its
entry values are preserved for payAll by copying q slots. -/
def compute : Job (Code α × Nat) :=
  let q := types.length
  let t := tables types L
  let j := stagesJob t.val types q none (fun a => L a)
  let c := trim j.val
  ⟨(c,scan none c),
    t.plan ▷ pass q (block [read,cast,write]) ▷
    repeatFor q (pass q (block [read,write])) ▷ j.plan ▷ finishPlan j.val⟩

theorem compute_val :
    (compute types L).val = (direct types L,scan none (direct types L)) := by
  simp only [compute,stages_val,tables_val,direct]

theorem compute_cost : (compute types L).work ≤ bound types.length := by
  let q := types.length
  let t := tables types L
  let j := stagesJob t.val types q none (fun a => L a)
  have a : cost t.plan ≤ 700*cube q := tables_cost types L
  have b : cost j.plan ≤ 2+q*(7200*phaseRate q) := stages_cost ..
  have c : cost (finishPlan j.val) ≤ 1100*cube q := by
    dsimp only [j];rw [stages_val]
    exact finish_cost (stages_size ..).1 (stages_size ..).2
  have le : cube q ≤ cube q * logSteps q := Nat.le_mul_of_pos_right _ (log_pos _)
  have d : q * (7200*phaseRate q) ≤ 7200*(cube q*logSteps q) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ q))
    exact le_of_eq (by unfold phaseRate rate cube;grind)
  have e : cost (pass q (block [read,cast,write]) ▷ repeatFor q (pass q (block [read,write]))) +
      2 ≤ 40*cube q := by
    simp only [pass_cost,cost,List.length_cons,List.length_nil,cube_expand]
    rw [Nat.mul_add q 2,← Nat.mul_assoc];omega
  change cost (t.plan ▷ pass q (block [read,cast,write]) ▷
    repeatFor q (pass q (block [read,write])) ▷ j.plan ▷ finishPlan j.val) ≤
      10000*(cube q*logSteps q)
  simp only [cost] at e ⊢
  omega

end CompressedJump.Scheduler.Fast.RAM
