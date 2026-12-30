import MathProofs.HasseJump.AnnotationWires

/-! # Prefix guards for literal choices in an arbitrary block -/

namespace HasseJump.Clique.Verifier.Sparse.Circuit
open CountProgram CountProgram.Builder CountProgram.Guarded Finset
open Binary (Word)

def guardBits (o : ℕ) (x : Word) : Mask :=
  List.replicate o (true,true) ++ x.map fun b => (!b,b)

theorem guard_length (o : ℕ) (x : Word) : (guardBits o x).length = o + x.length := by
  simp only [guardBits,List.length_append,List.length_replicate,List.length_map]

private theorem first (b : Bool) (w : Word) (a : Bool × Bool) (m : Mask) :
    allows (b :: w) (a :: m) = ((bif b then a.2 else a.1) && allows w m) := by
  unfold allows
  rw [List.length_cons,all_range_succ]
  simp only [List.getD_cons_zero,List.getD_cons_succ]

theorem guard_eq (w : Word) (o : ℕ) (x : Word) :
    allows w (guardBits o x) = Ledger.fits (w.drop o) x := by
  induction o generalizing w with
  | zero =>
    rw [List.drop_zero]
    induction x generalizing w with
    | nil => cases w <;> exact allows_empty _
    | cons b x ih =>
      cases w with
      | nil => rfl
      | cons a w =>
        change allows (a :: w) ((!b,b) :: guardBits 0 x) = _
        rw [first,ih,Ledger.fits]
        cases a <;> cases b <;> rfl
  | succ o ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      have step : guardBits (o+1) x = (true,true) :: guardBits o x := by
        simp only [guardBits,List.replicate_succ,List.cons_append]
      rw [step,first,ih,List.drop_succ_cons]
      cases a <;> rfl

noncomputable section
variable {A I : Type} [DecidableEq A] [Fintype I]

def choices (o : ℕ) (bits : I → Word) (val : I → A) (u : A) : RowLine :=
  (univ : Finset I).toList.flatMap fun i =>
    mark (guardBits o (bits i)) (wire 1 (decide (val i = u)))

def literal (n : ℕ) (bits : I → Word) (val : I → A) : Writer A :=
  fun o p => emit p (choices o bits val) (Ledger.literal n bits val).layout

theorem literal_works (n : ℕ) (bits : I → Word) (val : I → A) :
    Works (Ledger.literal n bits val) (literal n bits val) := by
  refine ⟨Ledger.dominated_literal _ _ _,?_⟩
  intro w o p base
  refine emit_spec base (Ledger.literal n bits val).layout (choices o bits val)
    ((Ledger.literal n bits val).coeff (w.drop o)) ?_
  intro u _
  let g := fun i => if Ledger.fits (w.drop o) (bits i) then
      (if val i = u then 1 else 0) else (0 : ℕ)
  have eq : (Ledger.literal n bits val).coeff (w.drop o) u =
      ((univ : Finset I).toList.map g).sum := by
    classical
    rw [Ledger.coeff,Ledger.eval_literal,← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  let f := fun i => mark (guardBits o (bits i)) (wire 1 (decide (val i = u)))
  rw [eq,choices,resolve_flat w _ f (fun i => resolve w (f i)) (fun _ => rfl)]
  apply sum_lines
  intro i _
  dsimp only [f]
  rw [resolve_mark,guard_eq]
  cases e : Ledger.fits (w.drop o) (bits i) with
  | false =>
    simp only [g,e,Bool.cond_false,ite_eq_right Bool.false_ne_true,Nat.cast_zero]
    exact Builder.zero _
  | true =>
    by_cases h : val i = u
    · simp [g,e,h,wire]
      simpa only [mul_one] using Builder.product (one_cell base) (one_cell base)
    · simp [g,e,h,wire]
      exact Builder.zero _

end
end HasseJump.Clique.Verifier.Sparse.Circuit
