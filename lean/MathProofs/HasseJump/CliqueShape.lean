import MathProofs.HasseJump.CliqueAnnotation

/-! # The conversion keeps the original cuts

Erasing links, paints and colour names gives the same tree, with the same
vertex at each leaf. Thus a linear cut tree stays linear. The question
budget can use the input length even though the output has more unary nodes.
-/

namespace HasseJump.Clique
open Term

inductive Cuts (V : Type) where
  | empty
  | leaf (x : V)
  | fork (l r : Cuts V)

variable {V K : Type}

def cuts : Term V K → Cuts V
  | .empty _ => .empty
  | .leaf x _ => .leaf x
  | .fork l r => .fork (cuts l) (cuts r)
  | .link _ _ t => cuts t
  | .paint _ _ t => cuts t

def slots (k : ℕ) : Cuts V → ℕ
  | .empty => 0
  | .leaf _ => 2
  | .fork l r => slots k l + slots k r + (k*k + k*k)

theorem cuts_links (ps : List (K × K)) (t : Term V K) :
    cuts (links ps t) = cuts t := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact ih

theorem slots_le (k : ℕ) (t : Term V K) :
    slots k (cuts t) ≤ t.nodes * (2*k*k+2) := by
  rw [Nat.mul_assoc 2]
  induction t with
  | empty i => exact Nat.zero_le _
  | leaf x i => rw [cuts,slots,nodes,one_mul]; omega
  | fork l r il ir =>
    rw [cuts,slots,nodes,Nat.add_mul,Nat.add_mul,one_mul]
    omega
  | paint i j t ih =>
    rw [cuts,nodes,Nat.add_mul]
    exact ih.trans (Nat.le_add_right _ _)
  | link i j t ih =>
    rw [cuts,nodes,Nat.add_mul]
    exact ih.trans (Nat.le_add_right _ _)

variable [DecidableEq K]

theorem cuts_paints (f : K → K) (ks : List K) (t : Term V K) :
    cuts (paints f ks t) = cuts t := by
  induction ks with
  | nil => rfl
  | cons i ks ih =>
    simp only [paints]
    split <;> exact ih

variable [DecidableEq V] [Fintype V]

theorem convert_cuts (D : V → V → Prop) [DecidableRel D]
    (ks : List (Hue K)) (t : Term V K) (s : Bool) :
    cuts (directedTerm D ks t s) = cuts t := by
  induction t generalizing s with
  | empty i => rfl
  | leaf x i => rfl
  | fork l r il ir =>
    simp only [directedTerm,finish,cuts_paints,cuts_links,cuts,il,ir]
  | paint i j t ih => rw [directedTerm,cuts_paints,cuts,ih]
  | link i j t ih => exact ih s

theorem questions_slots (ks : List K) (t : Term V K) :
    (questions ks t).length = slots ks.length (cuts t) := by
  induction t with
  | empty i => rfl
  | leaf x i => rfl
  | fork l r il ir =>
    simp only [questions,List.length_append,List.length_map,List.length_product,cuts,slots,il,ir]
  | paint i j t ih => exact ih
  | link i j t ih => exact ih

theorem questions_length (ks : List K) (t : Term V K) :
    (questions ks t).length ≤ t.nodes * (2 * ks.length * ks.length + 2) :=
  (questions_slots ks t).trans_le (slots_le _ _)

theorem orient_length {k : ℕ} (lt : V → V → Prop) [DecidableRel lt] (t : Term V (Fin k)) :
    (questions (palette k) (orient lt t)).length ≤ t.nodes * (2 * (4*k) * (4*k) + 2) := by
  rw [questions_slots,orient,convert_cuts,palette_length]
  exact slots_le _ _

end HasseJump.Clique
