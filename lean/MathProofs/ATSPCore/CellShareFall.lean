import MathProofs.ATSPCore.CellShareWord

/-! Use the evaluator's two stored arithmetic bodies also for closing
the path and keeping the best value across all predecessor guesses. -/
namespace ATSPCore.Cells
open Circuit
variable {V : Type} {b e : ℕ}

abbrev SharedFall (V : Type) (b e : ℕ) := SCmd (FallCell V b e) Bool (UnitArgs e)

def fallBody (c : Arithmetic e) (i : Bool) : Cmd (UnitArgs e ⊕ FallCell V b e) :=
  (unitBody c i).rename (Sum.map id FallCell.word)

def fallOp (add : Bool) (x y z : Circuit.Lane e → FallCell V b e) : SharedFall V b e :=
  .call add (Sum.elim x (Sum.elim y z))

lemma inline_fallOp (c : Arithmetic e) (add : Bool) (x y z : Circuit.Lane e → FallCell V b e) :
    (fallOp add x y z).inline (fallBody c) = fallUnit (if add then c.plus else c.least) x y z := by
  simp only [fallOp, SCmd.inline, fallBody, unitBody, fallUnit, unitCmd, rename_netCmd]
  congr 1
  funext i
  cases i <;> rfl

variable [Fintype V] [DecidableEq V] (o : Emit.Order V) (n j : ℕ) (a : V)

def sharePredecessor (v : V) : SharedFall V b e :=
  .seq (.ofCmd (argsCmd o j a v))
  (.seq ((shareEval o o n j).rename FallCell.word)
  (.seq (.ofCmd (closeCmd v a))
  (.seq (fallOp true FallCell.close (fun l => .word (.res j l)) FallCell.sum)
  (.seq (fallOp false FallCell.best FallCell.sum FallCell.out)
    (.ofCmd (copyScalar FallCell.out FallCell.best))))))

def shareFall : SharedFall V b e :=
  .seq (.ofCmd (tableCmd o))
  (.seq (.ofCmd (clearScalar FallCell.best))
    (o.items.foldr (fun v p => .seq (if v = a then .nop else sharePredecessor o n j a v) p) .nop))

theorem share_fall (c : Arithmetic e) :
    (shareFall o n j a).inline (fallBody (b := b) c) = fallCmd o c n j a := by
  have h (v : V) : (sharePredecessor o n j a v).inline (fallBody (b := b) c) =
      guessCmd o c n j a v := by
    have ev := SCmd.inline_rename (FallCell.word : WordCell V V e → FallCell V b e)
      (unitBody c) (shareEval o o n j)
    rw [share_eval] at ev
    change SCmd.inline (fallBody c) _ = _ at ev
    simp only [sharePredecessor, SCmd.inline, SCmd.inline_ofCmd, ev, inline_fallOp, guessCmd]
    rfl
  simp only [shareFall, fallCmd, SCmd.inline, SCmd.inline_ofCmd]
  congr 2
  induction o.items with
  | nil => rfl
  | cons v l ih =>
    rw [List.foldr_cons, each_cons, SCmd.inline, ih]
    split
    · rfl
    · rw [h]

variable (I : Type) [Fintype I]

def shareFirst : SCmd (RunCell V I b e) Bool (UnitArgs e) :=
  match o.items with
  | [] => .nop
  | u :: _ => .seq (.ofCmd (put false (fallAt (.word .zero))))
      ((shareFall o (Fintype.card V) j u).rename fallAt)

def firstBody (c : Arithmetic e) (i : Bool) : Cmd (UnitArgs e ⊕ RunCell V I b e) :=
  (fallBody c i).rename (Sum.map id fallAt)

omit [Fintype I] in
theorem share_first (c : Arithmetic e) :
    (shareFirst o j I).inline (firstBody (b := b) I c) = fallFirst I o c j := by
  unfold shareFirst fallFirst
  cases o.items with
  | nil => rfl
  | cons u l =>
    have h := SCmd.inline_rename (fallAt : FallCell V b e → RunCell V I b e)
      (fallBody c) (shareFall o (Fintype.card V) j u)
    rw [share_fall] at h
    exact congrArg (Cmd.seq _) h

variable [Emit.Enum V] [Emit.Enum I] [DecidableEq I]

/-- Expand the arithmetic calls first, then the recovery calls. -/
theorem nested_recovery (c : Arithmetic e) (J K : ℕ) :
    (compactRecover o J K).inline (fun
      | none => ((shareFirst o j I).inline (firstBody (b := b) I c)).rename Sum.inr
      | some t => recoverBody V I b e o t) =
      recoverCmd o J K c j (fun _ => fallFirst I o c j) := by
  simp only [share_first]
  exact compact_inline o J K c j

end ATSPCore.Cells

namespace ATSPCore.Cells.SCmd
lemma calls_le_inline {A ι P : Type} (B : ι → Cmd (P ⊕ A)) (p : SCmd A ι P) :
    p.calls ≤ (p.inline B).size := by
  induction p with
  | call i ρ =>
    rw [calls, inline, size_rename]
    cases B i <;> simp [Cmd.size]
  | _ => simp only [calls, inline, Cmd.size]; omega
end ATSPCore.Cells.SCmd

namespace ATSPCore.Build
open Circuit ATSPCore.Cells

theorem sLaidOut_first {V : Type} [Fintype V] [DecidableEq V] (I : Type) [Fintype I]
    [DecidableEq I] (b : ℕ) {e : ℕ} (o : Emit.Order V) (c : Arithmetic e) (j : ℕ) :
    let M := (fallCode (Fintype.card V) e (Fintype.card V) j + 2) * (2*(3*(e+2))+3)
    let U := 2 * scalarGates e + 2*(e+2) + 3
    let v := evalWidth o.items.length (Fintype.card V)
    SLaidOut (unitParams e) (shareFirst o j I) (firstBody (b := b) I c) (3*M) M v (3*U) U v := by
  intro M U v
  let B := firstBody (b := b) (V := V) I c
  let p := shareFirst (e := e) (b := b) o j I
  have h := fallFirst_size (b := b) (I := I) o c j
  refine ⟨layout_of_nodes ?_ ?_, fun i => layout_of_nodes ?_ ?_⟩
  · have eq := SCmd.size_enc (unitParams e) B p
    have hc := SCmd.calls_le_inline B p
    unfold B p at eq hc
    rw [share_first, unitParams_length] at eq
    rw [share_first] at hc
    have hm := Nat.mul_le_mul_right (2*(3*(e+2))+2) (hc.trans h)
    unfold M
    rw [show 2*(3*(e+2))+3 = 2*(3*(e+2))+2+1 by omega, Nat.mul_succ]
    omega
  · apply (SCmd.top_enc _ (firstBody I c) _).trans
    rw [share_first]
    exact max_le Nat.one_le_two_pow (fallFirst_top V I b e o c j fun a =>
      (fall_top o c (Fintype.card V) j a).trans
        ((eval_top o o c (Fintype.card V) j).trans (eval_top_le _ _)))
  · rw [firstBody, fallBody, size_rename, size_rename, unitBody, size_unit]
    have h₁ := c.addSize
    have h₂ := c.minSize
    unfold U
    split <;> omega
  · rw [firstBody, fallBody, Cmd.top_rename, Cmd.top_rename]
    have z : (unitBody (V := V) (Q := V) c i).top = 0 := Cmd.top_net _ _ _ _ _ _ _ _
    rw [z]
    exact Nat.zero_le _

end ATSPCore.Build
