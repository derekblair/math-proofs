import MathProofs.HasseJump.CountingLayoutCost

/-! # A nonadaptive reduction of a counting function to one decision problem

The decoder receives the original instance and a flat Boolean list.
Its running time and output size must fit the source allowance on
every such list. The target's own size measure and the written size
of the whole question list are charged separately.
-/

namespace HasseJump.WeightedCNF
open HasseTreedepth Param CountingEncode

def withList (B : Parameterized) (A : Type) [Code A] : Parameterized where
  I := B.I × A
  size z := B.size z.1
  param z := B.param z.1

def WordTable (M : CostModel) (P : Problem) (T : ParamProblem)
    (qs : P.base.I → List T.I) : Prop :=
  FPTComputable M P.base qs ∧
  FPTBound P.base (fun x => csize (qs x)) ∧
  (∃ b : ℕ → ℕ, ∀ x, ∀ q ∈ qs x, T.param q ≤ b (P.base.param x)) ∧
  (∃ (f : ℕ → ℕ) (e : ℕ), ∀ x, ∀ q ∈ qs x,
    T.size q ≤ f (P.base.param x) * (P.base.size x+1)^e) ∧
  ∃ (read : P.base.I × List Bool → List ℕ) (t : P.base.I × List Bool → ℕ),
    (∀ x, read (x,(qs x).map T.answer) = word (P.value x)) ∧
    M.Runs read t ∧
    FPTBound (withList P.base (List Bool)) (fun z => t z + csize (read z))

namespace WordTable

variable {M : CostModel} {P : Problem} {T : ParamProblem} {qs : P.base.I → List T.I}

theorem product {B : Parameterized} {s t : B.I → ℕ}
    (hs : FPTBound B s) (ht : FPTBound B t) : FPTBound B (fun x => s x * t x) := by
  obtain ⟨f,d,h⟩ := hs
  obtain ⟨g,e,k⟩ := ht
  refine ⟨fun i => f i * g i,d+e,fun x => (Nat.mul_le_mul (h x) (k x)).trans_eq ?_⟩
  dsimp only
  rw [pow_add]
  ac_rfl

theorem fixed (B : Parameterized) (c : ℕ) : FPTBound B (fun _ => c) :=
  ⟨fun _ => c,0,fun _ => by simp⟩

theorem letters (r : WordTable M P T qs) :
    FPTBound P.base (fun x => (qs x).length) := by
  obtain ⟨f,e,h⟩ := r.2.1
  exact ⟨f,e,fun x => (length_le_csize _).trans (h x)⟩

theorem sum_cost (r : WordTable M P T qs) {t : T.I → ℕ}
    (h : FPTBound T.toParameterized t) :
    FPTBound P.base (fun x => ((qs x).map t).sum) := by
  obtain ⟨b,param⟩ := r.2.2.1
  obtain ⟨f,d,sz⟩ := r.2.2.2.1
  obtain ⟨g,e,cost⟩ := h
  let factor := fun k => Param.sup g (b k) * (f k+1)^e
  let each := fun x => factor (P.base.param x) * (P.base.size x+1)^(d*e)
  have one : FPTBound P.base each := ⟨factor,d*e,fun _ => le_rfl⟩
  obtain ⟨a,j,lim⟩ := product r.letters one
  refine ⟨a,j,fun x => le_trans ?_ (lim x)⟩
  exact sum_map_le_of_mem (v := t) fun q hq =>
    (cost q).trans (query_bound g e (param x q hq) (sz x q hq))

theorem map_cost (r : WordTable M P T qs) {A : Type} [Code A] {f : T.I → A}
    (h : FPTComputable M T.toParameterized f) :
    ∃ v, M.Runs (List.map f) v ∧ FPTBound P.base (fun x => v (qs x)) := by
  obtain ⟨_,run,time⟩ := h
  obtain ⟨c,all⟩ := M.mapList run
  exact ⟨_,all,product (fixed _ c)
    (sum_time (sum_time (r.sum_cost time) r.letters) (fixed _ 1))⟩

theorem bool_size (ys : List Bool) : csize ys ≤ 3*ys.length+1 := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [csize_cons,List.length_cons]
    have := csize_bool_le y
    omega

/-- Run the decider on every occurrence and retain the answer list. -/
theorem run (r : WordTable M P T qs) (h : FPT M T) :
    ∃ t, M.Runs (fun x => ((qs x).map T.answer,word (P.value x))) t ∧
      FPTBound P.base (fun x => t x + csize (qs x) + csize ((qs x).map T.answer) +
        csize (word (P.value x))) := by
  obtain ⟨_,ok,_,decider,time⟩ := h
  have answer : FPTComputable M T.toParameterized T.answer :=
    ⟨_,M.of_eq decider (fun q => (ParamProblem.eq_answer ok q).symm),time⟩
  obtain ⟨v,solve,hv⟩ := r.map_cost answer
  obtain ⟨t,ask,ht⟩ := r.1
  obtain ⟨read,u,correct,finish,f,d,lim⟩ := r.2.2.2.2
  obtain ⟨a,save⟩ := M.ident (α := P.base.I)
  obtain ⟨b,keep⟩ := M.snd (α := P.base.I) (β := List Bool)
  let ys := fun x => (qs x).map T.answer
  have readTime : FPTBound P.base (fun x => u (x,ys x) + csize (read (x,ys x))) :=
    ⟨f,d,fun x => lim (x,ys x)⟩
  have tape := sum_time (product (fixed _ 3) r.letters) (fixed _ 1)
  have extra := sum_time (sum_time readTime r.2.1) tape
  obtain ⟨g,e,bound⟩ := sum_time (sum_time (sum_time ht hv) (fixed _ (a+b))) extra
  have machine := M.comp (M.pair save (M.comp ask solve)) (M.pair keep finish)
  refine ⟨_,M.of_eq machine ?_,g,e,fun x => ?_⟩
  · intro x
    exact congrArg (fun y => (ys x,y)) (correct x).symm
  · apply le_trans _ (bound x)
    change a + (t x + v (qs x)) + (b + u (x,ys x)) + csize (qs x) + csize (ys x) +
      csize (word (P.value x)) ≤ t x + v (qs x) + (a+b) +
      (u (x,ys x) + csize (read (x,ys x)) + csize (qs x) + (3*(qs x).length+1))
    have small := bool_size ((qs x).map T.answer)
    dsimp only [ys]
    rw [List.length_map] at small
    rw [correct]
    omega

end WordTable
end HasseJump.WeightedCNF
