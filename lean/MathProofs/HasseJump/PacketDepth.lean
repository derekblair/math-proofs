import MathProofs.HasseTreedepth.TreeMachine

/-! # Depth growth in a tree-machine computation

A literal can return a deep tree in one step. Start the depth bound
above every literal of the fixed program as well as the input. Each
pairing then costs a step for the one extra level it can create.
-/

namespace HasseJump.Clique.Verifier.PacketDepth
open HasseTreedepth Param

def depth : BTree → ℕ
  | .leaf _ => 0
  | .node x y => max (depth x) (depth y) + 1

def literalBudget : Prog → ℕ
  | .id | .hd | .tl | .op _ => 0
  | .lit t => depth t
  | .node p q | .comp p q | .loop p q => literalBudget p + literalBudget q
  | .cond c p q => literalBudget c + literalBudget p + literalBudget q

theorem left (x y : BTree) : depth x ≤ depth (.node x y) :=
  (le_max_left (depth x) (depth y)).trans (Nat.le_succ _)

theorem right (x y : BTree) : depth y ≤ depth (.node x y) :=
  (le_max_right (depth x) (depth y)).trans (Nat.le_succ _)

theorem depth_le_size (x : BTree) : depth x ≤ x.size := by
  induction x with
  | leaf _ => exact Nat.zero_le _
  | node l r il ir =>
    rw [depth,BTree.size]
    exact Nat.succ_le_succ (max_le (il.trans (Nat.le_add_right _ _))
      (ir.trans (Nat.le_add_left _ _)))

private theorem arith_depth (o : Op) (x : BTree) : depth (x.arith o) = 0 := by
  cases x with
  | leaf _ => rfl
  | node l r => cases l <;> cases r <;> rfl

theorem eval_bound {p : Prog} {x y : BTree} {n : ℕ} (h : Eval p x y n) :
    ∀ d, literalBudget p ≤ d → depth x ≤ d → depth y ≤ d+n := by
  induction h with
  | id => exact fun _ _ hx => hx.trans (Nat.le_add_right _ _)
  | lit =>
    intro d hp _
    rw [literalBudget] at hp
    exact hp.trans (Nat.le_add_right _ _)
  | hd x =>
    intro d _ hx
    cases x with
    | leaf _ => exact Nat.zero_le _
    | node l r => exact (left l r).trans (hx.trans (Nat.le_add_right _ _))
  | tl x =>
    intro d _ hx
    cases x with
    | leaf _ => exact Nat.zero_le _
    | node l r => exact (right l r).trans (hx.trans (Nat.le_add_right _ _))
  | op =>
    intro d _ _
    rw [arith_depth]
    exact Nat.zero_le _
  | node _ _ il ir =>
    intro d hp hx
    rw [literalBudget] at hp
    rw [depth]
    apply Nat.succ_le_succ
    exact max_le ((il d (by omega) hx).trans (Nat.add_le_add_left (Nat.le_add_right _ _) d))
      ((ir d (by omega) hx).trans (Nat.add_le_add_left (Nat.le_add_left _ _) d))
  | @comp p q x y z m n _ _ il ir =>
    intro d hp hx
    rw [literalBudget] at hp
    have hy := il d (by omega) hx
    exact (ir (d+m) (by omega) hy).trans (by omega)
  | condTrue _ _ _ _ ih | condFalse _ _ _ _ ih =>
    intro d hp hx
    rw [literalBudget] at hp
    exact (ih d (by omega) hx).trans (by omega)
  | loopStop => exact fun _ _ hx => hx.trans (Nat.le_add_right _ _)
  | @loopStep c p x v y z m n k _ _ _ _ _ body rest =>
    intro d hp hx
    have sub := hp
    rw [literalBudget] at sub
    have hy := body d (by omega) hx
    exact (rest (d+n) (hp.trans (Nat.le_add_right _ _)) hy).trans (by omega)

theorem list_depth {A : Type} [Code A] (xs : List A) : xs.length ≤ depth (enc xs) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.length_cons,enc_cons,depth]
    exact Nat.succ_le_succ (ih.trans (le_max_right _ _))

theorem machine {A B : Type} [Code A] [Code B] {f : A → B} {τ : A → ℕ}
    (run : treeModel.Runs f τ) :
    ∃ a c : ℕ, ∀ x, depth (enc (f x)) ≤ csize x + a + c * (τ x + 1) := by
  obtain ⟨p,c,exec⟩ := run
  refine ⟨literalBudget p,c,fun x => ?_⟩
  obtain ⟨n,h,hn⟩ := exec x
  exact (eval_bound h (csize x + literalBudget p) (Nat.le_add_left _ _)
    ((depth_le_size _).trans (Nat.le_add_right _ _))).trans (Nat.add_le_add_left hn _)

end HasseJump.Clique.Verifier.PacketDepth
