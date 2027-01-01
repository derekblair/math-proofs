import MathProofs.HasseJump.CountingSubstitute

/-! # The exact extra condition for replacing the digit oracle

The decision reduction bounds sizes in the target's own measure.
Written code size is a separate charge. It suffices to check the
flattened output on the actual source inputs.
-/

namespace HasseJump.WeightedCNF.WordTable
open HasseTreedepth Param

variable {M : CostModel} {P : Problem} {T U : ParamProblem}
  {qs : P.base.I → List T.I} (r : WordTable M P T qs) (R : TTReduction M T U)

theorem row_overhead {A : Type} [Code A] (xs : List (List A)) :
    csize xs = csize xs.flatten + 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    have := csize_append h t.flatten
    rw [csize_cons,List.flatten_cons,List.length_cons]
    omega

include r in
theorem substitute_iff :
    WordTable M P U (fun x => ((qs x).map R.queries).flatten) ↔
      FPTBound P.base (fun x => csize (((qs x).map R.queries).flatten)) := by
  refine ⟨fun table => table.2.1,fun flat => r.substitute_rows R ?_⟩
  obtain ⟨g,e,lim⟩ := sum_time flat (product (fixed _ 2) r.letters)
  refine ⟨g,e,fun x => ?_⟩
  dsimp only
  rw [row_overhead,List.length_map]
  exact lim x

include r in
theorem substitute (codes : FPTBound T.toParameterized (fun q => csize (R.queries q))) :
    WordTable M P U (fun x => ((qs x).map R.queries).flatten) := by
  apply r.substitute_rows R
  obtain ⟨g,e,lim⟩ := sum_time (sum_time (r.sum_cost codes) r.letters) (fixed _ 1)
  refine ⟨g,e,fun x => ?_⟩
  dsimp only
  rw [csize_list,List.length_map,List.map_map]
  exact lim x

include r in
/-- When the new problem controls its own codes, the charge is automatic. -/
theorem substitute_of_size (codes : FPTBound U.toParameterized csize) :
    WordTable M P U (fun x => ((qs x).map R.queries).flatten) := by
  apply r.substitute R
  obtain ⟨g,e,code⟩ := codes
  obtain ⟨f,d,sz⟩ := R.size_le
  let factor := fun k => Param.sup g (R.paramBound k) * (f k+1)^e
  have each : FPTBound T.toParameterized
      (fun x => factor (T.param x) * (T.size x+1)^(d*e)) :=
    ⟨factor,d*e,fun _ => le_rfl⟩
  have len := R.length_le
  obtain ⟨a,j,lim⟩ := sum_time (sum_time (product len each) len) (fixed _ 1)
  refine ⟨a,j,fun x => le_trans ?_ (lim x)⟩
  dsimp only
  rw [csize_list]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  exact sum_map_le_of_mem (v := csize) fun q hq =>
    (code q).trans (query_bound g e (R.param_le x q hq) (sz x q hq))

end HasseJump.WeightedCNF.WordTable
