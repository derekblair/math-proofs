import MathProofs.HasseJump.RankPeak

/-! # Strict improvement survives an accepted table join -/
namespace HasseJump.Sheets
open Finset Frontier SignedDecisions
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] (w : Weight V)
    {A B D : Finset V} {L R S T : Arcs V} {b c i : List V}

theorem transfer_test (m : Seam A B b c i L R) {k l : Test}
    (h : Match w (unionR L R) b k l) {f g : V → ℕ} (s : Real L S f) (t : Real R T g)
    {x y : ℤ} (hx : x ≤ (selectionWeight (clip w) S : ℤ))
    (hy : y ≤ (selectionWeight (clip w) T : ℤ)) :
    let K := fun a => transfer b c i a (stateOf S b f) x (stateOf T c g) y
    K k = K l ∧ (x < (selectionWeight (clip w) S : ℤ) ∨
      y < (selectionWeight (clip w) T : ℤ) → K l = 0) := by
  have sep : ∀ z ∈ endsOf R, z ∈ b → z ∈ i := by
    intro z hz hb
    rw [← List.mem_toFinset,m.meet]
    exact mem_inter.mpr ⟨m.lb (List.mem_toFinset.mpr hb),m.right hz⟩
  have code (U : Arcs V) (a : List V) (v : V → ℕ) : (stateOf U a v).g = codeL a v := rfl
  simp only [transfer,project_state b i m.nb m.il,project_state c i m.nc m.ir,code]
  by_cases e : codeL i f = codeL i g
  · obtain ⟨g',r,eq⟩ := relabel m.ni m.il sep t e
    have ex : expand i b (project c i (stateOf T c g)) (stateOf S b f).g =
        stateOf T b g' := by
      rw [project_state c i m.nc m.ir,code,eq]
      exact expand_state sep t g'
    simp only [ite_eq_left e,pass,ex]
    by_cases ok : compat (stateOf S b f) (stateOf T b g') = true
    · obtain ⟨u,real,co⟩ := exists_glue_real b m.nb L R m.apart s r ok
      have add : selectionWeight (clip w) (unionR S T) =
          selectionWeight (clip w) S + selectionWeight (clip w) T :=
        weight_union (clip w) (fun _ _ => unionR_true) fun a d l' =>
          Bool.eq_false_iff.mpr fun r' => Bool.eq_false_iff.mp
            (m.apart.1 a d (s.1 a d l')) (t.1 a d r')
      have val := h _ u real (x+y) (by rw [add,Nat.cast_add]; exact add_le_add hx hy)
      have st : stateOf (unionR S T) b u =
          merge (stateOf S b f) (stateOf T b g') := by
        rw [← merge_stateOf]
        simp only [stateOf,co]
      rw [st,add,Nat.cast_add] at val
      simp only [ite_eq_left ok]
      exact ⟨congrArg (fun z => polarity (codeL i f).toFinset.card * z) val.1,
        fun strict => by rw [val.2 (by omega),mul_zero]⟩
    · simp [ok]
  · simp [e]

theorem model_zero (p : Rule V) :
    model p w A b L (fun _ _ => 0) = 0 := by simp [model,integral,cell]

theorem attach_peak (p : Rule V) (m : Seam A B b c i L R) (cover : A ∪ B = D)
    {P Q : SumTable} (left : Peak w p A L b P) (right : Peak w p B R c Q) :
    Peak w p D (unionR L R) b (attach b c i P Q) := by
  intro k l h
  rw [attach_model p w m cover]
  unfold attach
  apply left
  intro S f s x hx
  constructor
  · apply right
    intro T g t y hy
    have v := transfer_test w m h s t hx hy
    exact ⟨v.1,fun e => v.2 (.inr e)⟩
  · intro strict
    rw [← model_zero (A := B) (b := c) (L := R) w p]
    refine model_peak w p B R c _ _ ?_
    intro T g t y hy
    refine ⟨?_,fun _ => rfl⟩
    exact (transfer_test w m h s t hx hy).2 (.inl strict)

end
end HasseJump.Sheets
