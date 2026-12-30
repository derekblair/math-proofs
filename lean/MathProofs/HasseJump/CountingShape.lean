import MathProofs.HasseJump.CountingCalls

/-! # Recovering a composite decision list from lengths alone

The generator can compute the shape by timing only List.length on
each sublist. In particular no polynomial bound on the full code of
any individual inner query enters the time to reconstruct the shape.
-/

namespace HasseJump.WeightedCNF.CallTable
open HasseTreedepth Param CountingPosition CountingPosition.Flat
open WordTable (product fixed bool_size)

variable {M : CostModel} {P : Problem} {T U : ParamProblem} {qs : P.base.I → List T.I}
  (r : CallTable M P T qs) (R : TTReduction M T U)

def shape (xs : List T.I) := xs.map fun q => (R.queries q).length

def merge (z : List Bool × List ℕ) := (restore z.2 z.1).map R.combine

theorem merge_correct (xs : List T.I) :
    merge R (((xs.map R.queries).flatten).map U.answer,shape R xs) = xs.map T.answer := by
  have eq : shape R xs = (xs.map R.queries).map List.length := by
    simp only [shape,List.map_map,Function.comp_def]
  rw [eq]
  exact WordTable.evaluate_correct R xs

private theorem sampled_size (rows : List (List ℕ)) (y : List Bool) :
    csize (rows.map fun row => row.map fun i => y.getD i false) ≤ 3*csize rows := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have le := bool_size (row.map fun i => y.getD i false)
    rw [List.length_map] at le
    have := length_le_csize row
    rw [List.map_cons,csize_cons,csize_cons]
    omega

theorem merge_time :
    ∃ t, M.Runs (merge R) t ∧ PolyIn t (fun z => csize z.2) := by
  obtain ⟨_,scan,ps⟩ := restore_time (M := M) (shape := fun ns => ns) PTS.ident
  obtain ⟨c,e,run⟩ := R.combine_runs
  have step : PTS M R.combine := PTS.of_bool ⟨_,run,c,e,fun y =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (length_le_csize y)) _)⟩
  obtain ⟨_,finish,pf⟩ := (PTS.map' step).1
  have input : PolyIn (fun z : List Bool × List ℕ => csize z.2)
      (fun z => csize z.2) := PolyIn.self
  have plan := PolyIn.comp (f := Prod.snd) (layout_time (M := M)).2 input
  have bound : PolyIn (fun z : List Bool × List ℕ => csize (restore z.2 z.1))
      (fun z => csize z.2) :=
    ((PolyIn.const 3).mul plan).mono fun z => sampled_size _ z.1
  have runAll := M.comp scan finish
  exact ⟨_,runAll,ps.add (PolyIn.comp
    (f := fun z : List Bool × List ℕ => restore z.2 z.1) pf bound)⟩

include r in
theorem shape_time : FPTComputable M P.base (fun x => shape R (qs x)) := by
  obtain ⟨_,gen,hg⟩ := R.computable
  obtain ⟨c,d,size⟩ := M.length (α := U.I)
  have poly : PolyIn (fun l : List U.I => c * (l.length+1)^d) List.length :=
    ⟨c,d,fun _ => le_rfl⟩
  have bound := charge (B := T.toParameterized) R.queries poly R.length_le
  have step : FPTComputable M T.toParameterized (fun q => (R.queries q).length) :=
    ⟨_,M.comp gen size,sum_time hg bound⟩
  obtain ⟨_,compute,time⟩ := r.map_cost step
  obtain ⟨_,ask,ha⟩ := r.generate
  exact ⟨_,M.comp ask compute,sum_time ha time⟩

theorem shape_size_eq (xs : List T.I) :
    csize (shape R xs) = (shape R xs).sum + 2*xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold shape at *
    rw [List.map_cons,csize_cons,csize_nat,ih,List.sum_cons,List.length_cons]
    omega

include r in
theorem shape_size : FPTBound P.base (fun x => csize (shape R (qs x))) := by
  have bound := sum_time (r.sum_cost R.length_le) (product (fixed _ 2) r.count)
  obtain ⟨f,d,lim⟩ := sum_time bound (fixed _ 1)
  exact ⟨f,d,fun x => (shape_size_eq R _).le.trans (lim x)⟩

end HasseJump.WeightedCNF.CallTable
