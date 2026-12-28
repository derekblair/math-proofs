import MathProofs.HasseJump.WeightedRows

/-! # Agreement with a single feasible selection on every cut

For rejected runs the banks need have no meaning. A passing root gives
the same global selection to both children of every union.
-/

namespace HasseJump.Clique.Verifier.Weighted
open Term Finset HasseTreedepth

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V]

private theorem empty_bank (xs : List V) (i : K) (S : V → V → Bool) :
    (fun _ _ => none) = bank xs (.empty i) S := by
  funext b j
  symm
  rw [bank,save,List.find?_eq_none]
  simp [ports,verts]

private theorem leaf_bank (xs : List V) (v : V) (i : K) (a b : Bool) {S : V → V → Bool}
    (flags : Boundary S (.leaf v i) (fun _ : Unit => v) (Script.graph (.leaf (i,a,b)))) :
    (single xs v i a b).1.2 = bank xs (.leaf v i) S := by
  unfold single bank
  apply congrArg (save xs (.leaf v i))
  funext d
  have bit : (if d then b else a) = true ↔ v ∈ ports (.leaf v i) S d := by
    exact flags d ()
  ext x
  by_cases e : x = v
  · subst x
    by_cases h : (if d then b else a) = true
    · rw [if_pos h]
      exact iff_of_true (mem_singleton_self v) (bit.mp h)
    · rw [if_neg h]
      exact iff_of_false (notMem_empty _) (fun hv => h (bit.mpr hv))
  · have no : x ∉ ports (.leaf v i) S d :=
      fun h => e (mem_singleton.mp (mem_filter.mp h).1)
    by_cases h : (if d then b else a) = true <;> simp [h,e,no]

variable [Fintype K] {xs : List V} {w : V × V → ℕ} {t : Term V K}
  {X : Type} {f : X → V} {s : Script K X} {z : Row V K}
  {S : V → V → Bool} {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
  {D : V → V → Prop}

theorem Draw.payload (h : Draw xs w t X f s z) (all : ∀ x, x ∈ xs)
    (ctx : t.Context true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (ok : Feasible (coversB lt) S) (legal : Script.Legal s)
    (inside : Inside S f (Script.graph s)) (flags : Boundary S t f (Script.graph s)) :
    z.1.2 = bank xs t S ∧ z.2 = bill w t.verts t.verts S := by
  induction h with
  | empty i => exact ⟨empty_bank xs i S,by simp [start,bill,verts]⟩
  | leaf v i a b =>
    have no : ¬ S v v = true := fun e => (inside () ()).mpr e
    exact ⟨leaf_bank xs v i a b flags,by simp [single,bill,verts,no]⟩
  | @paint t _ _ _ z i j _ ih =>
    obtain ⟨e,m⟩ := ih ctx.paint legal.1
      ((unary_inside _ _ (recode i j) (fun _ _ => False) _).mp inside) flags
    refine ⟨?_,m⟩
    change save xs (.paint i j t) (load t z.1.2) = save xs (.paint i j t) (ports t S)
    rw [e,load_bank all ctx.paint reach ok]
  | @link t _ _ _ z i j _ ih =>
    obtain ⟨e,m⟩ := ih ctx.link legal.1
      ((unary_inside _ _ id (rect true i j) _).mp inside) flags
    refine ⟨?_,m⟩
    change save xs (.link i j t) (load t z.1.2) = save xs (.link i j t) (ports t S)
    rw [e,load_bank all ctx.link reach ok]
  | fork p q dl dr il ir =>
    have left := dl.parse.choose_spec.named ctx.left.valid
    have right := dr.parse.choose_spec.named ctx.right.valid
    rw [Script.graph] at inside
    have entries := (recorded_iff left right inside).mp legal.2.2.1
    have ds := (boundary_fork ok left right ctx.valid.2.2 inside).mp flags
    have es := (inside_fork _ _).mp inside
    obtain ⟨a,b⟩ := il ctx.left legal.1 es.1 ds.1
    obtain ⟨c,d⟩ := ir ctx.right legal.2.1 es.2.1 ds.2
    simp only [joinRow,a,b,c,d,entries.1,entries.2]
    exact fork_eq w all ctx reach ok

theorem Draw.accepted (h : Draw xs w t X f s z) (all : ∀ x, x ∈ xs)
    (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (passed : Sparse.pass z.1.1 = true) :
    ∃ S, Feasible (coversB lt) S ∧ z.2 = selectionWeight w S := by
  obtain ⟨_,parse⟩ := h.parse
  obtain ⟨S,inside⟩ := parse.selection term
  rw [Sparse.pass_iff,h.report] at passed
  obtain ⟨legal,flags,ok⟩ := (parse.pass_named term reach inside).mp passed
  have eq := (h.payload all term.context reach ok legal inside flags).2
  rw [eq_univ_of_forall term.2.1,bill_univ] at eq
  exact ⟨S,ok,eq⟩

theorem attainable (xs : List V) (w : V × V → ℕ) (all : ∀ x, x ∈ xs)
    (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (ok : Feasible (coversB lt) S) :
    ∃ (X : Type) (f : X → V) (s : Script K X) (z : Row V K),
      Draw xs w t X f s z ∧ Sparse.pass z.1.1 = true ∧ z.2 = selectionWeight w S := by
  obtain ⟨X,f,s,parse,legal,inside,flags⟩ :=
    write [] term.context (covers_arc reach) (fun x y e => (reach x y).mpr (.single e)) ok
  obtain ⟨z,h⟩ := draw_of_parse xs w parse
  have eq := (h.payload all term.context reach ok legal inside flags).2
  rw [eq_univ_of_forall term.2.1,bill_univ] at eq
  refine ⟨X,f,s,z,h,?_,eq⟩
  rw [Sparse.pass_iff,h.report]
  exact (parse.pass_named term reach inside).mpr ⟨legal,flags,ok⟩

end HasseJump.Clique.Verifier.Weighted
