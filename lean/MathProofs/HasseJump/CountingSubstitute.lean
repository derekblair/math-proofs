import MathProofs.HasseJump.CountingFlat

/-! # Substituting a decision truth table at each counting query

The inner combiner of a PR #191 truth table takes only a list of bits.
All its calls can be made after one flat batch, even when some inner
lists are empty. The new combiner regenerates all sublists.
-/

namespace HasseJump.WeightedCNF.WordTable
open HasseTreedepth Param CountingPosition CountingPosition.Flat

variable {M : CostModel} {P : Problem} {T U : ParamProblem}
  {qs : P.base.I → List T.I} (r : WordTable M P T qs) (R : TTReduction M T U)

def evaluate (z : List Bool × List (List U.I)) :=
  (restore (z.2.map List.length) z.1).map R.combine

theorem evaluate_correct (xs : List T.I) :
    evaluate R (((xs.map R.queries).flatten).map U.answer,xs.map R.queries) =
      xs.map T.answer := by
  have inv (rows : List (List U.I)) :
      restore (rows.map List.length) (rows.flatten.map U.answer) =
        rows.map (List.map U.answer) := by
    have len : (rows.map (List.map U.answer)).map List.length = rows.map List.length := by
      simp only [List.map_map,Function.comp_def,List.length_map]
    rw [List.map_flatten,← len,restore_flatten]
  unfold evaluate
  rw [inv,List.map_map,List.map_map]
  apply List.map_congr_left
  intro q _
  change R.combine ((R.queries q).map U.answer) = T.answer q
  exact Bool.eq_iff_iff.mpr ((R.correct q).symm.trans (T.answer_eq_true q).symm)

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

theorem evaluate_time :
    ∃ s, M.Runs (evaluate R) s ∧
      PolyIn s (fun z : List Bool × List (List U.I) => csize z.2) := by
  have shape : PTS M (List.map (@List.length U.I)) := PTS.map' PTS.length
  obtain ⟨_,scan,ps⟩ := restore_time shape
  obtain ⟨c,e,run⟩ := R.combine_runs
  have step : PTS M R.combine := PTS.of_bool ⟨_,run,c,e,fun y =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (length_le_csize y)) _)⟩
  obtain ⟨_,finish,pf⟩ := (PTS.map' step).1
  have layoutBound := PolyIn.comp (f := fun z : List Bool × List (List U.I) => z.2)
    (shape.comp layout_time).2 PolyIn.self
  have bounded : PolyIn
      (fun z : List Bool × List (List U.I) => csize (restore (z.2.map List.length) z.1))
      (fun z => csize z.2) :=
    ((PolyIn.const 3).mul layoutBound).mono fun z => sampled_size _ z.1
  exact ⟨_,M.comp scan finish,ps.add (PolyIn.comp
    (f := fun z : List Bool × List (List U.I) => restore (z.2.map List.length) z.1)
    pf bounded)⟩

include r in
theorem sublists (codes : FPTBound T.toParameterized (fun q => csize (R.queries q))) :
    FPTComputable M P.base (fun x => (qs x).map R.queries) ∧
    FPTBound P.base (fun x => csize ((qs x).map R.queries)) := by
  obtain ⟨_,ask,ht⟩ := r.1
  obtain ⟨_,emit,hv⟩ := r.map_cost R.computable
  refine ⟨⟨_,M.comp ask emit,sum_time ht hv⟩,?_⟩
  obtain ⟨g,e,lim⟩ := sum_time (sum_time (r.sum_cost codes) r.letters) (fixed _ 1)
  refine ⟨g,e,fun x => ?_⟩
  rw [csize_list,List.length_map,List.map_map]
  exact lim x

include r in
/-- A parameterized decision reduction controls question size but
may use a size measure distinct from code size. Charge the written
inner list explicitly. -/
theorem substitute (codes : FPTBound T.toParameterized (fun q => csize (R.queries q))) :
    WordTable M P U (fun x => ((qs x).map R.queries).flatten) := by
  obtain ⟨make,size⟩ := r.sublists R codes
  obtain ⟨read,_,correct,finish,hu⟩ := r.2.2.2.2
  obtain ⟨v,decode,hv⟩ := recover (evaluate_time R) make size finish hu
  obtain ⟨_,emit,ht⟩ := make
  obtain ⟨_,flatten,p⟩ := PT.flatten (α := U.I) (M := M)
  have extra := CountingPosition.charge (B := P.base) (fun x => (qs x).map R.queries) p size
  obtain ⟨g,e,lim⟩ := size
  obtain ⟨b,param⟩ := r.2.2.1
  obtain ⟨f,d,sz⟩ := r.2.2.2.1
  obtain ⟨l,j,sub⟩ := R.size_le
  refine ⟨⟨_,M.comp emit flatten,sum_time ht extra⟩,
    ⟨g,e,fun x => (csize_flatten_le _).trans (lim x)⟩,
    ⟨fun k => Param.sup R.paramBound (b k),?_⟩,
    ⟨fun k => Param.sup l (b k) * (f k+1)^j,d*j,?_⟩,
    _,v,?_,decode,hv⟩
  · intro x q h
    obtain ⟨line,hl,hq⟩ := List.mem_flatten.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    exact (R.param_le a q hq).trans (le_sup _ (param x a ha))
  · intro x q h
    obtain ⟨line,hl,hq⟩ := List.mem_flatten.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    exact (sub a q hq).trans (query_bound l j (param x a ha) (sz x a ha))
  · intro x
    exact (congrArg (fun ys => read (x,ys)) (evaluate_correct R (qs x))).trans (correct x)

end HasseJump.WeightedCNF.WordTable
