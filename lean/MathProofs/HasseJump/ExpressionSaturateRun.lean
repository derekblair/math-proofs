import MathProofs.HasseJump.ExpressionSaturateLinks
import MathProofs.HasseJump.ExpressionIteration

/-! # Exact simulation of all rounds, including the tie rule -/

namespace HasseJump.Clique.Search.Saturated.Numeric
open HasseTreedepth Param Coded Slots.Syntax

def accept (d : Bool) (P : PosetCode) (k : ℕ) (r : Digits) (w : Tape) :=
  decide (w.length ≤ limit P.N k) &&
    (((List.range P.N).all fun x => decide (colour (Coded.read w).1 x = shade (r,[]) x)) &&
      matchesGraph d P ([],[]) w)

def keep (d : Bool) (P : PosetCode) (k : ℕ) (ps : List Tape) (r : Digits) :=
  let extra := block d P k r
  pick ((ps.map fun w => w ++ extra).filter (accept d P k r))

def stepList (d : Bool) (P : PosetCode) (k : ℕ) (rs : List Digits) (b : List Tape) :=
  rs.flatMap (keep d P k (candidates P.N k b))

def run (d : Bool) (P : PosetCode) (k j : ℕ) : List Tape :=
  (stepList d P k (paintRows P.N k))^[j] []

def trial (d : Bool) (P : PosetCode) (k : ℕ) :=
  pick ((run d P k (horizon P.N)).filter (Coded.finish d P))

variable {P : PosetCode} {d : Bool} {G : Fin P.N → Fin P.N → Prop} [DecidableRel G]
  {k : ℕ} {r : Digits}

private theorem digits_iff (a b : Option (Fin k)) :
    (a.map fun i => i.val+1).getD 0 = (b.map fun i => i.val+1).getD 0 ↔ a = b := by
  cases a <;> cases b <;> simp [Fin.val_inj]

theorem accept_eq (g : Reflects d P G) (hr : r ∈ paintRows P.N k)
    (t : Term (Fin P.N) (Fin k)) :
    accept d P k r (named t) = check d G (paintKey P.N k r) t := by
  apply Bool.eq_iff_iff.mpr
  have len : (named t).length = t.nodes := encode_length Fin.val Fin.val t
  have zero : (decode P.N k ([],[])).2 = fun _ => false := rfl
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,all_range,matchesGraph_iff g,
    zero,check_iff,len]
  by_cases ok : t.Valid
  · simp only [(read_spec ok).1,shade_first (a := (r,[])) (k := k) hr,digits_iff]
    exact and_congr Iff.rfl (and_congr ⟨fun h => funext h,fun h => congrFun h⟩ Iff.rfl)
  · exact ⟨fun h => (ok h.2.2.valid).elim,fun h => (ok h.2.2.valid).elim⟩

theorem keep_eq (g : Reflects d P G) (hr : r ∈ paintRows P.N k)
    (ps : Bank (Fin P.N) (Fin k)) :
    keep d P k (ps.map named) r = ((select d G ps (paintKey P.N k r)).map named).toList := by
  let ls := Term.links (V := Fin P.N) (pairs G (paintKey P.N k r))
  have add : ((ps.map named).map fun w => w ++ block d P k r) = (ps.map ls).map named := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun t _ => append_eq g hr t
  have eq : accept d P k r ∘ (named (n := P.N) (k := k)) =
      check d G (paintKey P.N k r) := funext (accept_eq g hr)
  rw [keep,add,List.filter_map,eq,pick_eq] <;> rfl

private theorem collect (g : Reflects d P G) (ps : Bank (Fin P.N) (Fin k))
    (rs : List Digits) (sub : rs ⊆ paintRows P.N k) :
    rs.flatMap (keep d P k (ps.map named)) =
      ((rs.map (paintKey P.N k)).filterMap (select d G ps)).map named := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    rw [List.flatMap_cons,keep_eq g (sub List.mem_cons_self),
      ih (fun _ h => sub (List.mem_cons_of_mem a h)),List.map_cons,List.filterMap_cons]
    cases select d G ps (paintKey P.N k a) <;> rfl

theorem step_eq (g : Reflects d P G) (b : Bank (Fin P.N) (Fin k)) :
    stepList d P k (paintRows P.N k) (b.map named) = (round d G b).map named := by
  rw [stepList,candidates_eq,collect g _ _ (fun _ h => h),paintRows_eq] <;> rfl

theorem run_eq (g : Reflects d P G) (k j : ℕ) :
    run d P k j = (table d G k j).map named := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,Function.iterate_succ_apply',← run,ih,step_eq g,Saturated.succ]

theorem trial_eq (g : Reflects d P G) (k : ℕ) :
    trial d P k = ((Saturated.find d G k).map named).toList := by
  have eq : Coded.finish d P ∘ (named (n := P.N) (k := k)) = finalBit d G := funext (Coded.finish_eq g)
  rw [trial,run_eq g,List.filter_map,eq,pick_eq,Saturated.find]

end HasseJump.Clique.Search.Saturated.Numeric
