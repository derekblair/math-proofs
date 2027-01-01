import MathProofs.HasseJump.ExpressionPick
import MathProofs.HasseJump.ExpressionJudgeCost

/-! # Exact simulation of the ordered expression tables

The empty list of answers denotes failure. A successful test has a
singleton list, even if the graph being presented has no vertices.
-/

namespace HasseJump.Clique.Search.Coded
open HasseTreedepth Param Slots.Syntax

def advance (d : Bool) (P : PosetCode) (k : ℕ) (rs : List Row) (b : List Tape) :=
  let ps := candidates P.N k b
  rs.flatMap fun a => pick (ps.filter (judge d P a))

def iterate (d : Bool) (P : PosetCode) (k j : ℕ) : List Tape :=
  (advance d P k (rows P.N k))^[j] []

def probe (d : Bool) (P : PosetCode) (k : ℕ) :=
  pick ((iterate d P k (horizon P.N)).filter (finish d P))

variable {P : PosetCode} {d : Bool} {G : Fin P.N → Fin P.N → Prop} [DecidableRel G]

private theorem collect {k : ℕ} (g : Reflects d P G) (ps : Bank (Fin P.N) (Fin k))
    (rs : List Row) (sub : rs ⊆ rows P.N k) :
    (rs.flatMap fun a => pick ((ps.map named).filter (judge d P a))) =
      ((rs.map (decode P.N k)).filterMap fun a => best (ps.filter (test d G P.N a))).map named := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    have e : judge d P a ∘ (named (n := P.N) (k := k)) = test d G P.N (decode P.N k a) :=
      funext (judge_eq g (sub List.mem_cons_self))
    rw [List.flatMap_cons,List.filter_map,e,pick_eq,ih (fun _ h => sub (List.mem_cons_of_mem a h))]
    simp only [List.map_cons,List.filterMap_cons]
    cases best (ps.filter (test d G P.N (decode P.N k a))) <;> rfl

theorem advance_eq {k : ℕ} (g : Reflects d P G) (b : Bank (Fin P.N) (Fin k)) :
    advance d P k (rows P.N k) (b.map named) =
      (step d G (List.finRange P.N) (List.finRange k) b).map named := by
  simp only [advance,candidates_eq]
  rw [collect g (pool (List.finRange P.N) (List.finRange k) b)
    (rows P.N k) (fun _ h => h),rows_eq]
  simp only [step,List.length_finRange]

theorem iterate_eq (g : Reflects d P G) (k j : ℕ) :
    iterate d P k j = (bank d G (List.finRange P.N) (List.finRange k) j).map named := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate,Function.iterate_succ_apply',← iterate,ih,advance_eq g,bank_succ]

theorem probe_eq (g : Reflects d P G) (k : ℕ) :
    probe d P k = ((search d G k).map named).toList := by
  have e : finish d P ∘ (named (n := P.N) (k := k)) = finalBit d G := funext (finish_eq g)
  rw [probe,iterate_eq g,List.filter_map,e,pick_eq,search]

variable {M : CostModel}

theorem pts_advance (d : Bool) :
    PTS M fun q : PosetCode × ℕ × List Row × List Tape =>
      advance d q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let Q := PosetCode × ℕ × List Row × List Tape
  have p : PTS M fun q : Q => q.1 := PTS.fst
  have ps : PTS M fun q : Q => candidates q.1.N q.2.1 q.2.2.2 :=
    ((p.comp pts_N).pair (PTS.snd.fst'.pair PTS.snd.snd'.snd')).comp pts_candidates
  have kept : PTS M fun q : Q × Row =>
      (candidates q.1.1.N q.1.2.1 q.1.2.2.2).filter (judge d q.1.1 q.2) :=
    PTS.filter₂ (P := fun q : Q × Row => judge d q.1.1 q.2) (pts_up ps)
      (pts_judge d (pts_up (pts_up p)) PTS.fst.snd' PTS.snd)
  exact PTS.flatMap₂ (F := fun (q : Q) a =>
    pick ((candidates q.1.N q.2.1 q.2.2.2).filter (judge d q.1 a))) PTS.snd.snd'.fst'
    (kept.comp pts_pick)

end HasseJump.Clique.Search.Coded
