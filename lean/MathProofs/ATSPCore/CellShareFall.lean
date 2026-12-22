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

end ATSPCore.Cells
