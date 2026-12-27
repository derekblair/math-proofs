import MathProofs.HasseJump.SlotColours

/-! # Tagging each node with its output bank

A fork consumes its left table in bank false and its right table in
bank true. Unary nodes preserve the bank. The reverse scan also counts
vertices, including when the tape contains empty terms.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Finset

abbrev Node := Bool × OpCode
abbrev Marking := ℕ × List Bool × List Node

def mark (s : Marking) (o : OpCode) : Marking :=
  let b := s.2.1.getD 0 false
  let tail := s.2.1.tail
  let bs := bif decide (o.1 = 2) then true :: false :: tail else
    bif decide (o.1 < 2) then tail else b :: tail
  (s.1 + (bif decide (o.1 = 1) then 1 else 0),bs,(b,o) :: s.2.2)

def annotate (xs : Tape) : ℕ × List Node :=
  let s := xs.reverse.foldl mark (0,[false],[])
  (s.1,s.2.2)

variable {V : Type}

def tagged : Term V ℕ → Bool → List Node
  | .empty i, b => [(b,0,i,0)]
  | .leaf _ i, b => [(b,1,i,0)]
  | .fork l r, b => tagged l false ++ tagged r true ++ [(b,2,0,0)]
  | .paint i j t, b => tagged t b ++ [(b,3,i,j)]
  | .link i j t, b => tagged t b ++ [(b,4,i,j)]

variable [DecidableEq V] {t : Term V ℕ}

theorem mark_term (ok : t.Valid) (b : Bool) (n : ℕ) (bs : List Bool) (xs : List Node) :
    (anonymous id t).reverse.foldl mark (n,b :: bs,xs) =
      (n + t.verts.card,bs,tagged t b ++ xs) := by
  unfold anonymous
  induction t generalizing b n bs xs with
  | empty i => rw [Term.verts,card_empty]; rfl
  | leaf x i => rw [Term.verts,card_singleton]; rfl
  | fork l r il ir =>
    rw [encode,List.reverse_append,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.foldl_cons,List.foldl_append]
    have move : mark (n,b :: bs,xs) (2,0,0) =
        (n,true :: false :: bs,(b,2,0,0) :: xs) := rfl
    rw [move,ir ok.2.1,il ok.1,tagged,Term.verts,
      card_union_of_disjoint (disjoint_left.mpr (fun x => ok.2.2 x)),Nat.add_assoc,Nat.add_comm r.verts.card]
    simp only [List.append_assoc,List.singleton_append]
  | paint i j t ih =>
    rw [encode,List.reverse_append,List.reverse_singleton,List.singleton_append,List.foldl_cons]
    change (encode (fun _ => 0) id t).reverse.foldl mark
      (n,b :: bs,(b,3,i,j) :: xs) = _
    rw [ih ok,tagged,List.append_assoc,List.singleton_append,Term.verts]
  | link i j t ih =>
    rw [encode,List.reverse_append,List.reverse_singleton,List.singleton_append,List.foldl_cons]
    change (encode (fun _ => 0) id t).reverse.foldl mark
      (n,b :: bs,(b,4,i,j) :: xs) = _
    rw [ih ok.1,tagged,List.append_assoc,List.singleton_append,Term.verts]

theorem annotate_eq [Fintype V] {G : V → V → Prop} (h : t.Presents true G) :
    annotate (anonymous id t) = (Fintype.card V,tagged t false) := by
  have all : t.verts = univ := eq_univ_of_forall h.2.1
  simp only [annotate,mark_term h.1,all,card_univ,Nat.zero_add,List.append_nil]

end HasseJump.Clique.Slots.Syntax.Compiler
