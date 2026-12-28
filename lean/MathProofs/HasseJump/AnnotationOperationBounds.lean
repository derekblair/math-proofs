import MathProofs.HasseJump.AnnotationGrowth

/-! # Bounds on the masks and instructions at a map or product -/

namespace HasseJump.Clique.Verifier.Sparse.Circuit
open CountProgram CountProgram.Builder CountProgram.Guarded

variable {m n k : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B]
  {a : Ledger A} {b : Ledger B} {s : Writer A} {t : Writer B}

theorem Limits.transfer (h : Limits a s m n) (pos : 1 ≤ m) (g : A → B)
    (src : a.layout.length ≤ m) (dst : (a.map g).layout.length ≤ m) :
    Limits (a.map g) (Circuit.transfer a g s) m (n+1) := by
  intro o p d off masks lines
  have child := h o p d off masks lines
  refine child.append (emit_growth pos child.masks child.lines (a.map g).layout
    (gather a g (s o p).2) dst ?_ ?_)
  · exact fun _ => short_mark (a := []) (Nat.zero_le _) _
  · intro u
    rw [gather,mark,List.length_map]
    refine le_trans (singles _ _ ?_) src
    intro x
    rw [wire]
    cases decide (g x = u) <;> simp

theorem Limits.cross (h : Limits a s m n) (u : Limits b t m k) (pos : 1 ≤ m)
    (rows : (a.prod b).layout.length ≤ m) :
    Limits (a.prod b) (Circuit.cross a b s t) m (n+k+1) := by
  intro o p d off masks lines
  change o+(a.width+b.width) ≤ d at off
  rw [← Nat.add_assoc] at off
  let l := s o p
  let r := t (o+a.width) l.1
  have left := h o p d ((Nat.le_add_right _ b.width).trans off) masks lines
  have right := u (o+a.width) l.1 d off left.masks left.lines
  refine (left.append right).append (emit_growth pos right.masks right.lines
    (a.prod b).layout (crossLine l.2 r.2) rows ?_ ?_)
  · exact fun _ => short_mark (a := []) (Nat.zero_le _) _
  · exact fun _ => pos

theorem pair_rows (a : Ledger A) (b : Ledger B)
    (l : a.layout.length ≤ n) (r : b.layout.length ≤ k) :
    (a.prod b).layout.length ≤ n*k := by
  rw [Ledger.layout_length] at l r ⊢
  refine (Ledger.card_prod a b []).trans ?_
  rw [List.drop_nil]
  exact Nat.mul_le_mul l r

end HasseJump.Clique.Verifier.Sparse.Circuit
