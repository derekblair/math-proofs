import MathProofs.HasseJump.CountingShape

/-! # Unconditional truth-table composition for machine values

Apply the primitive flatten bound to the generated rows. Both terms
in it are already controlled by the two occurrence counts. No new
law of a cost model is required.
-/

namespace HasseJump.WeightedCNF.CallTable
open HasseTreedepth Param
open WordTable (product fixed)

variable {M : CostModel} {P : Problem} {T U : ParamProblem} {qs : P.base.I → List T.I}
  (r : CallTable M P T qs) (R : TTReduction M T U)

def expand (xs : List T.I) := (xs.map R.queries).flatten

theorem expand_length (xs : List T.I) : (expand R xs).length = (shape R xs).sum := by
  simp only [expand,List.length_flatten,List.map_map,Function.comp_def,shape]

include r in
theorem expand_count : FPTBound P.base (fun x => (expand R (qs x)).length) := by
  obtain ⟨f,d,h⟩ := r.sum_cost R.length_le
  exact ⟨f,d,fun x => (expand_length R _).le.trans (h x)⟩

include r in
theorem expand_time :
    ∃ t, M.Runs (expand R) t ∧ FPTBound P.base (fun x => t (qs x)) := by
  obtain ⟨_,emit,h⟩ := r.map_cost R.computable
  obtain ⟨c,flatten⟩ := M.flatten (α := U.I)
  have extra := product (fixed _ c) (sum_time (sum_time (r.expand_count R) r.count) (fixed _ 1))
  have write := M.comp emit flatten
  refine ⟨_,write,sum_time h ?_⟩
  obtain ⟨f,d,b⟩ := extra
  refine ⟨f,d,fun x => ?_⟩
  have hx := b x
  dsimp only at hx ⊢
  rw [expand,List.length_flatten] at hx
  rw [List.length_map]
  exact hx

include r in
/-- One application for each additional decision reduction. The
result again has the same interface on every supplied answer list. -/
theorem substitute : CallTable M P U (fun x => expand R (qs x)) := by
  obtain ⟨read,_,correct,finish,hu⟩ := r.decode
  obtain ⟨v,decode,hv⟩ := WordTable.recover (merge_time R) (r.shape_time R) (r.shape_size R)
    finish hu
  obtain ⟨_,gen,hg⟩ := r.generate
  obtain ⟨_,build,hb⟩ := r.expand_time R
  obtain ⟨b,param⟩ := r.parameter
  obtain ⟨f,d,sz⟩ := r.size
  obtain ⟨l,j,sub⟩ := R.size_le
  refine ⟨⟨_,M.comp gen build,sum_time hg hb⟩,r.expand_count R,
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
    exact (congrArg (fun ys => read (x,ys)) (merge_correct R (qs x))).trans (correct x)

end HasseJump.WeightedCNF.CallTable
