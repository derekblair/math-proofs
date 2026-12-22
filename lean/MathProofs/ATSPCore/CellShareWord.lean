import MathProofs.ATSPCore.CellShareFallbackKit

/-! The midpoint evaluator with two stored arithmetic bodies. Calls pass
three blocks of lanes. The zero cell and the register file remain global. -/
namespace ATSPCore.Cells
open Circuit

abbrev UnitArgs (b : ℕ) := Circuit.Lane b ⊕ Circuit.Lane b ⊕ Circuit.Lane b
abbrev SharedWord (V Q : Type) (b : ℕ) := SCmd (WordCell V Q b) Bool (UnitArgs b)

variable {V Q : Type} {b : ℕ}

def unitBody (c : Arithmetic b) (add : Bool) : Cmd (UnitArgs b ⊕ WordCell V Q b) :=
  unitCmd (.inr .zero) (fun i => .inr (.reg i)) (if add then c.plus else c.least)
    (fun i => .inl (.inl i)) (fun i => .inl (.inr (.inl i))) (fun i => .inl (.inr (.inr i)))

def unitCall (add : Bool) (x y z : Circuit.Lane b → WordCell V Q b) : SharedWord V Q b :=
  .call add (Sum.elim x (Sum.elim y z))

lemma inline_unit (c : Arithmetic b) (add : Bool) (x y z : Circuit.Lane b → WordCell V Q b) :
    (unitCall add x y z).inline (unitBody c) =
      unitCmd .zero .reg (if add then c.plus else c.least) x y z := by
  simp only [unitCall, SCmd.inline, unitBody, unitCmd, rename_netCmd]
  congr 1
  funext i
  cases i <;> rfl

def minCall (j : ℕ) (x out : Circuit.Lane b → WordCell V Q b) : SharedWord V Q b :=
  .seq (unitCall false (.res j) x out) (.ofCmd (copyScalar out (.res j)))

variable [Fintype V] [Fintype Q]
def leafCalls (oq : Emit.Order Q) (l : List V) : SharedWord V Q b :=
  l.foldr (fun v p => .seq (.test (.mask 0 v)
    (.seq (.ofCmd (fetchCmd oq v)) (minCall 0 .op .tmp)) .nop) p) .nop

variable (ov : Emit.Order V) (oq : Emit.Order Q)

def sharedLeaf : SharedWord V Q b :=
  .seq (.ofCmd (orInto .any ov.items (.mask 0)))
  (.seq (.ofCmd (orPairs .same oq.items (.src 0) (.dst 0) .t))
  (.seq (.ofCmd (clearScalar (.res 0)))
  (.seq (.gate (fun a e => !a && e) .any .same (.res 0 none))
    (leafCalls oq ov.items))))

def sharedStep (j : ℕ) (child : SharedWord V Q b) : SharedWord V Q b :=
  .seq (.ofCmd (firstCmd oq (j+1)))
  (.seq (.ofCmd (leftCmd ov oq j))
  (.seq child
  (.seq (.ofCmd (copyScalar (.res j) (.first (j+1))))
  (.seq (.ofCmd (rightCmd ov oq j))
  (.seq child
  (.seq (unitCall true (.first (j+1)) (.res j) .tmp)
  (.seq (minCall (j+1) .tmp .op)
  (.ofCmd (.seq (each oq.items fun z =>
      .gate (fun p q => p && !q) (.wait (j+1) z) (.cur (j+1) z) (.wait (j+1) z))
    (orInto (.go (j+1)) oq.items (.wait (j+1))))))))))))

def sharedLoop (j : ℕ) (child : SharedWord V Q b) : SharedWord V Q b :=
  .seq (.ofCmd (each oq.items fun z => put true (.wait (j+1) z)))
  (.seq (.ofCmd (orInto (.go (j+1)) oq.items (.wait (j+1))))
    (.loop oq.items.length (.go (j+1)) (sharedStep ov oq j child)))

variable (n : ℕ)

def sharedSubset (j : ℕ) (child : SharedWord V Q b) : SharedWord V Q b :=
  .seq (.ofCmd (countCmd (.below (j+1)) .t n ov.items (.sub (j+1))))
  (.seq (.ofCmd (halfCmd .ok .t (.below (j+1)) (.size (j+1)) n))
  (.seq (.test .ok (sharedLoop ov oq j child) .nop)
  (.ofCmd (.seq (tickCmd (.mask (j+1)) (.sub (j+1)) .carry .t .u ov.items)
    (.gate (fun p _ => !p) .carry .carry (.more (j+1)))))))

def shareEval : ℕ → SharedWord V Q b
  | 0 => sharedLeaf ov oq
  | j+1 =>
    .seq (.ofCmd (clearScalar (.res (j+1))))
    (.seq (.ofCmd (countCmd (.size (j+1)) .t (2*n) ov.items (.mask (j+1))))
    (.seq (.ofCmd (each ov.items fun v => put false (.sub (j+1) v)))
    (.seq (.ofCmd (put true (.more (j+1))))
      (.loop (2^n) (.more (j+1)) (sharedSubset ov oq n j (shareEval j))))))

theorem share_eval (c : Arithmetic b) (j : ℕ) :
    (shareEval ov oq n j).inline (unitBody c) = evalCmd ov oq c n j := by
  induction j with
  | zero =>
    have h (l : List V) : (leafCalls oq l).inline (unitBody c) =
        each l (fun v => .test (.mask 0 v) (.seq (fetchCmd oq v) (minCmd c 0 .op .tmp)) .nop) := by
      induction l with
      | nil => rfl
      | cons v l ih =>
        simp only [leafCalls, List.foldr_cons, each_cons, minCall, SCmd.inline, SCmd.inline_ofCmd,
          inline_unit, minCmd] at *
        rw [ih]
        rfl
    simp only [shareEval, sharedLeaf, evalCmd, leafCmd, SCmd.inline, SCmd.inline_ofCmd, h]
  | succ j ih =>
    simp only [shareEval, sharedSubset, sharedLoop, sharedStep, minCall, SCmd.inline,
      SCmd.inline_ofCmd, inline_unit, ih, evalCmd, nodeCmd, subsetStep, midLoop, midStep, minCmd]
    rfl

end ATSPCore.Cells
