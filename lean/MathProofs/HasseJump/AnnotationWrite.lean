import MathProofs.HasseJump.AnnotationRead

/-! # Constructing a legal annotation for each feasible selection -/

namespace HasseJump.Clique.Verifier
open Term HasseTreedepth

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V]
  {D : V → V → Prop} {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
  {t : Term V K} {S : V → V → Bool}

/-- The internal selection and the exposed ports use the same global
selection at every node, also before a link inserts its arcs. -/
theorem write (ks : List K) (ctx : t.Context true D)
    (lo : ∀ x y, Covers lt x y → D x y) (hi : ∀ x y, D x y → lt x y)
    (ok : Feasible (coversB lt) S) :
    ∃ (X : Type) (f : X → V) (s : Script K X),
      Spells ks t (answers ks t S) X f s ∧ Script.Legal s ∧
      Inside S f (Script.graph s) ∧ Boundary S t f (Script.graph s) := by
  induction t with
  | empty i =>
    exact ⟨Empty,Empty.elim,.empty,.empty i,trivial,fun x => Empty.elim x,fun _ x => Empty.elim x⟩
  | leaf v i =>
    let bit := fun b => flag (.leaf v i) v b S
    refine ⟨Unit,fun _ => v,.leaf (i,bit false,bit true),.leaf v i _ _,trivial,?_,?_⟩
    · intro x y
      exact iff_of_false id (fun e => irrefl_of lt v ((coversB_eq_true lt).mp (ok.1 v v e)).1)
    · intro b x
      cases b <;> exact decide_eq_true_iff
  | paint i j t ih =>
    obtain ⟨X,f,s,parse,legal,inside,flags⟩ := ih ctx.paint
    have next := Spells.paint i j parse
    have bd : Boundary S (.paint i j t) f
        (Script.graph (.unary (recode i j) (fun _ _ => False) s)) := flags
    exact ⟨X,f,_,next,⟨legal,bd.room (next.named ctx.valid) ctx lo hi ok⟩,
      (unary_inside f (Script.graph s) (recode i j) (fun _ _ => False) S).mpr inside,bd⟩
  | link i j t ih =>
    obtain ⟨X,f,s,parse,legal,inside,flags⟩ := ih ctx.link
    have next := Spells.link i j parse
    have bd : Boundary S (.link i j t) f
        (Script.graph (.unary id (rect true i j) s)) := flags
    exact ⟨X,f,_,next,⟨legal,bd.room (next.named ctx.valid) ctx lo hi ok⟩,
      (unary_inside f (Script.graph s) id (rect true i j) S).mpr inside,bd⟩
  | fork l r il ir =>
    obtain ⟨X,f,s,pl,sl,al,bl⟩ := il ctx.left
    obtain ⟨Y,h,z,pr,sr,ar,br⟩ := ir ctx.right
    have left := pl.named ctx.left.valid
    have right := pr.named ctx.right.valid
    have inside := join_inside ctx lo hi ok left right al ar bl br
    have bd := (boundary_fork ok left right ctx.valid.2.2 inside).mpr ⟨bl,br⟩
    have entries := (recorded_iff left right inside).mpr ⟨rfl,rfl⟩
    have parse := Spells.fork (panel l r S) (panel r l S) pl pr
    rw [answers_fork]
    exact ⟨X ⊕ Y,Sum.elim f h,_,parse,
      ⟨sl,sr,entries,bd.room (parse.named ctx.valid) ctx lo hi ok⟩,inside,bd⟩

end HasseJump.Clique.Verifier
