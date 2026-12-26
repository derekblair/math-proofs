import MathProofs.ATSPCore.CellCompact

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

omit [Fintype V] [Fintype Q] in
lemma SCmd.bodyNodes_ofCmd {A ι P : Type} (body : ι → Cmd (P ⊕ A)) (p : Cmd A) :
    (SCmd.ofCmd p).bodyNodes body = 0 := by
  induction p <;> simp_all [SCmd.ofCmd, SCmd.bodyNodes]

/-- Count code sites, independent of how often loops visit them. -/
theorem eval_sites (B : Bool → Cmd (UnitArgs b ⊕ WordCell V Q b)) (j : ℕ) :
    let p := shareEval (b := b) ov oq n j
    p.calls + 2 = 2^j * (ov.items.length + 2) ∧
    p.bodyNodes B + ((B true).size + (B false).size) =
      2^j * (ov.items.length * (B false).size + ((B true).size + (B false).size)) := by
  induction j with
  | zero =>
    have h (l : List V) : (leafCalls (b := b) oq l).calls = l.length ∧
        (leafCalls oq l).bodyNodes B = l.length * (B false).size := by
      induction l with
      | nil => simp [leafCalls, SCmd.calls, SCmd.bodyNodes]
      | cons v l ih =>
        simp only [leafCalls, List.foldr_cons, minCall, unitCall, SCmd.calls, SCmd.bodyNodes,
          SCmd.calls_ofCmd, SCmd.bodyNodes_ofCmd, List.length_cons, Nat.add_mul, one_mul] at *
        constructor <;> omega
    simp only [shareEval, sharedLeaf, SCmd.calls, SCmd.bodyNodes, SCmd.calls_ofCmd,
      SCmd.bodyNodes_ofCmd, (h _).1, (h _).2, zero_add, pow_zero, one_mul, and_self]
  | succ j ih =>
    simp only [shareEval, sharedSubset, sharedLoop, sharedStep, minCall, unitCall, SCmd.calls,
      SCmd.bodyNodes, SCmd.calls_ofCmd, SCmd.bodyNodes_ofCmd, pow_succ, Nat.mul_comm (2^j) 2,
      Nat.mul_assoc]
    constructor <;> omega

def unitParams (b : ℕ) : List (UnitArgs b) :=
  (lanes b).map Sum.inl ++ (lanes b).map (Sum.inr ∘ Sum.inl) ++
    (lanes b).map (Sum.inr ∘ Sum.inr)

lemma mem_unitParams (x : UnitArgs b) : x ∈ unitParams b := by
  rcases x with x | (x | x) <;> simp [unitParams, mem_lanes]

lemma unitParams_length (b : ℕ) : (unitParams b).length = 3*(b+2) := by
  simp [unitParams]
  omega

theorem shareEval_size (c : Arithmetic b) (j : ℕ) :
    let p := shareEval (b := b) ov oq n j
    let B := unitBody (V := V) (Q := Q) c
    (p.enc (unitParams b)).size + ((2^j - 1) * (B true).size +
      (2^j * (ov.items.length + 1) - 1) * (B false).size) =
    (evalCmd ov oq c n j).size + (2^j * (ov.items.length + 2) - 2) * (2*(3*(b+2))+2) := by
  intro p B
  obtain ⟨hc, hb⟩ := eval_sites ov oq n B j
  have eq := SCmd.size_enc (unitParams b) B p
  unfold p B at eq
  rw [share_eval, unitParams_length] at eq
  have hp : 1 ≤ 2^j := Nat.one_le_two_pow
  have hq : 1 ≤ 2^j * (ov.items.length + 1) := Nat.mul_pos hp (Nat.succ_pos _)
  rw [← hc, Nat.add_sub_cancel, Nat.sub_mul, Nat.sub_mul, one_mul, one_mul]
  have a := Nat.mul_le_mul_right (B true).size hp
  have d := Nat.mul_le_mul_right (B false).size hq
  simp only [one_mul] at a d
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at hb
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul] at d ⊢
  unfold p B at *
  omega

end ATSPCore.Cells

namespace ATSPCore.Build
open Circuit ATSPCore.Cells

def sharedEvalCode (m r b n j : ℕ) :=
  evalCode m r b n j + (2^j * (m + 2) - 2) * (2*(3*(b+2))+2)

/-- Conservative main bound before crediting the removed arithmetic nodes.
The two bodies have fixed size bounds independent of depth. -/
theorem sLaidOut_eval {V Q : Type} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] {b : ℕ}
    (ov : Emit.Order V) (oq : Emit.Order Q) (c : Arithmetic b) (n j : ℕ) :
    let M := sharedEvalCode ov.items.length oq.items.length b n j
    let U := 2 * scalarGates b + 2*(b+2) + 3
    let v := evalWidth oq.items.length n
    SLaidOut (unitParams b) (shareEval ov oq n j) (unitBody c) (3*M) M v (3*U) U v := by
  intro M U v
  obtain ⟨-, -, hs, ht, -⟩ := laidOut_eval ov oq c n j
  refine ⟨layout_of_nodes ?_ ?_, fun i => layout_of_nodes ?_ ?_⟩
  · have eq := shareEval_size ov oq n c j
    unfold M sharedEvalCode
    omega
  · apply (SCmd.top_enc _ (unitBody c) _).trans
    rw [share_eval]
    exact max_le Nat.one_le_two_pow ht
  · rw [unitBody, size_unit]
    have h := c.addSize
    have k := c.minSize
    unfold U
    split <;> omega
  · have z : (unitBody (V := V) (Q := Q) c i).top = 0 := Cmd.top_net _ _ _ _ _ _ _ _
    rw [z]
    exact Nat.zero_le _

end ATSPCore.Build
