import MathProofs.HasseJump.CountingReplace

/-! # Counting with a list of machine values

A query occurrence costs at least one unit in this interface. An
additional charge for copying the full unary code of every occurrence
recovers exactly the earlier interface. Neither convention allows
recovery time to depend on the length of the supplied Boolean list.
-/

namespace HasseJump.WeightedCNF
open HasseTreedepth Param CountingEncode

structure CallTable (M : CostModel) (P : Problem) (T : ParamProblem)
    (qs : P.base.I → List T.I) : Prop where
  generate : FPTComputable M P.base qs
  count : FPTBound P.base (fun x => (qs x).length)
  parameter : ∃ b : ℕ → ℕ, ∀ x, ∀ q ∈ qs x, T.param q ≤ b (P.base.param x)
  size : ∃ (f : ℕ → ℕ) (e : ℕ), ∀ x, ∀ q ∈ qs x,
    T.size q ≤ f (P.base.param x) * (P.base.size x+1)^e
  decode : ∃ (read : P.base.I × List Bool → List ℕ), ∃ t,
    (∀ x, read (x,(qs x).map T.answer) = word (P.value x)) ∧
    M.Runs read t ∧
    FPTBound (withList P.base (List Bool)) (fun z => t z + csize (read z))

variable {M : CostModel} {P : Problem} {T : ParamProblem} {qs : P.base.I → List T.I}

theorem WordTable.calls (r : WordTable M P T qs) : CallTable M P T qs :=
  ⟨r.1,r.letters,r.2.2.1,r.2.2.2.1,r.2.2.2.2⟩

namespace CallTable
open WordTable (product fixed bool_size)

theorem written_iff :
    WordTable M P T qs ↔ CallTable M P T qs ∧ FPTBound P.base (fun x => csize (qs x)) :=
  ⟨fun r => ⟨r.calls,r.2.1⟩,
    fun ⟨r,h⟩ => ⟨r.generate,h,r.parameter,r.size,r.decode⟩⟩

theorem sum_cost (r : CallTable M P T qs) {t : T.I → ℕ}
    (h : FPTBound T.toParameterized t) :
    FPTBound P.base (fun x => ((qs x).map t).sum) := by
  obtain ⟨b,param⟩ := r.parameter
  obtain ⟨f,d,sz⟩ := r.size
  obtain ⟨g,e,cost⟩ := h
  let factor := fun k => Param.sup g (b k) * (f k+1)^e
  let each := fun x => factor (P.base.param x) * (P.base.size x+1)^(d*e)
  have one : FPTBound P.base each := ⟨factor,d*e,fun _ => le_rfl⟩
  obtain ⟨a,j,lim⟩ := product r.count one
  refine ⟨a,j,fun x => le_trans ?_ (lim x)⟩
  exact sum_map_le_of_mem (v := t) fun q hq =>
    (cost q).trans (query_bound g e (param x q hq) (sz x q hq))

theorem map_cost (r : CallTable M P T qs) {A : Type} [Code A] {f : T.I → A}
    (h : FPTComputable M T.toParameterized f) :
    ∃ v, M.Runs (List.map f) v ∧ FPTBound P.base (fun x => v (qs x)) := by
  obtain ⟨_,run,time⟩ := h
  obtain ⟨c,all⟩ := M.mapList run
  exact ⟨_,all,product (fixed _ c)
    (sum_time (sum_time (r.sum_cost time) r.count) (fixed _ 1))⟩

/-- Keep the questions, all answer bits and the source word in one
result. Charge each occurrence and both answer codes explicitly. -/
theorem run (r : CallTable M P T qs) (h : FPT M T) :
    ∃ t, M.Runs (fun x => (qs x,(qs x).map T.answer,word (P.value x))) t ∧
      FPTBound P.base (fun x => t x + (qs x).length + csize ((qs x).map T.answer) +
        csize (word (P.value x))) := by
  obtain ⟨_,ok,_,decider,time⟩ := h
  have answer : FPTComputable M T.toParameterized T.answer :=
    ⟨_,M.of_eq decider (fun q => (ParamProblem.eq_answer ok q).symm),time⟩
  obtain ⟨v,solve,hv⟩ := r.map_cost answer
  obtain ⟨t,ask,ht⟩ := r.generate
  obtain ⟨read,u,correct,finish,f,d,lim⟩ := r.decode
  obtain ⟨a,save⟩ := M.ident (α := P.base.I)
  obtain ⟨b,keep⟩ := M.snd (α := P.base.I) (β := List Bool)
  let ys := fun x => (qs x).map T.answer
  have readTime : FPTBound P.base (fun x => u (x,ys x) + csize (read (x,ys x))) :=
    ⟨f,d,fun x => lim (x,ys x)⟩
  have tape := sum_time (product (fixed _ 3) r.count) (fixed _ 1)
  have extra := sum_time (sum_time readTime r.count) tape
  have prep := sum_time (sum_time ht (sum_time ht hv)) (fixed _ (a+b))
  obtain ⟨g,e,bound⟩ := sum_time prep extra
  have machine := M.pair ask (M.comp (M.pair save (M.comp ask solve)) (M.pair keep finish))
  refine ⟨_,M.of_eq machine ?_,g,e,fun x => le_trans ?_ (bound x)⟩
  · intro x
    exact congrArg (fun y => (qs x,ys x,y)) (correct x).symm
  · change t x + (a + (t x + v (qs x)) + (b + u (x,ys x))) +
      (qs x).length + csize (ys x) + csize (word (P.value x)) ≤
      t x + (t x + v (qs x)) + (a+b) +
      (u (x,ys x) + csize (read (x,ys x)) + (qs x).length + (3*(qs x).length+1))
    have small := bool_size ((qs x).map T.answer)
    dsimp only [ys]
    rw [List.length_map] at small
    rw [correct]
    omega

end CallTable
end HasseJump.WeightedCNF
