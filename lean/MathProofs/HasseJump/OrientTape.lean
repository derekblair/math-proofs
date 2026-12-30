import MathProofs.HasseJump.OrientJoin
import MathProofs.HasseJump.SlotBanks
import MathProofs.HasseJump.SlotSyntaxGrid

/-! # Orientation of a named undirected postorder tape

The reverse bank pass keeps the leaf names. The forward pass ignores
input links, consults the final cover matrix and appends directed blocks.
-/
namespace HasseJump.Clique.Slots.Syntax.Orientation
open HasseTreedepth Param
open Compiler (mark annotate)
open Finset
abbrev Stack := List Frame
abbrev Env := PosetCode × ℕ
abbrev Data := PosetCode × ℕ × Tape

def advance (fs : Stack) (a : Compiler.Node) : Stack :=
  let o := a.2
  let r := fs.getD 0 []
  bif decide (o.1 = 0) then [] :: fs else
  bif decide (o.1 = 1) then [(o.2.2,o.2.1)] :: fs else
  bif decide (o.1 = 2) then (fs.getD 1 [] ++ r) :: fs.tail.tail else
  bif decide (o.1 = 3) then repaint o.2.1 o.2.2 r :: fs.tail else fs

def emit (e : Env) (fs : Stack) (a : Compiler.Node) : Tape :=
  let o := a.2
  let i := o.2.1
  let j := o.2.2
  let us := faces e.1 false (fs.getD 1 []) ++ faces e.1 true (fs.getD 0 [])
  bif decide (o.1 = 0) then [(0,pack (i,a.1,false),0)] else
  bif decide (o.1 = 1) then [(1,pack (i,a.1,outside e.1 [(j,i)] j),j)] else
  bif decide (o.1 = 2) then (2,0,0) :: passes e.1 e.2 a.1 us else
  bif decide (o.1 = 3) then recolour (shades e.2) (changeName i j) else []

/-- The same stack drives orientation, reading arcs and removing shortcuts.
Only the local block varies. Prior output never enters its arguments. -/
def writeBlock {E : Type} (block : E → Stack → Compiler.Node → Tape) (e : E)
    (s : Stack × Tape) (a : Compiler.Node) :=
  (advance s.1 a,s.2 ++ block e s.1 a)

def step (e : Env) := writeBlock emit e

def translate (q : Data) : Source :=
  (4*q.2.1,q.1.N,((annotate q.2.2).2.foldl (step (q.1,q.2.1)) ([],[])).2)

variable {n k : ℕ}

def nodes : Term (Fin n) (Fin k) → Bool → List Compiler.Node
  | .empty i, b => [(b,0,i.val,0)]
  | .leaf x i, b => [(b,1,i.val,x.val)]
  | .fork l r, b => nodes l false ++ nodes r true ++ [(b,2,0,0)]
  | .paint i j t, b => nodes t b ++ [(b,3,i.val,j.val)]
  | .link i j t, b => nodes t b ++ [(b,4,i.val,j.val)]

theorem mark_named {t : Term (Fin n) (Fin k)} (ok : t.Valid) (b : Bool)
    (m : ℕ) (bs : List Bool) (xs : List Compiler.Node) :
    (named t).reverse.foldl mark (m,b :: bs,xs) = (m+t.verts.card,bs,nodes t b ++ xs) := by
  unfold named
  induction t generalizing b m bs xs with
  | empty i => rw [Term.verts,card_empty]; rfl
  | leaf x i => rw [Term.verts,card_singleton]; rfl
  | fork l r il ir =>
    rw [encode,List.reverse_append,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.foldl_cons,List.foldl_append]
    have move : mark (m,b :: bs,xs) (2,0,0) =
        (m,true :: false :: bs,(b,2,0,0) :: xs) := rfl
    rw [move,ir ok.2.1,il ok.1,nodes,Term.verts,
      card_union_of_disjoint (disjoint_left.mpr (fun x => ok.2.2 x)),Nat.add_assoc,
      Nat.add_comm r.verts.card]
    simp only [List.append_assoc,List.singleton_append]
  | paint i j t ih =>
    rw [encode,List.reverse_append,List.reverse_singleton,List.singleton_append,List.foldl_cons]
    change (encode Fin.val Fin.val t).reverse.foldl mark
      (m,b :: bs,(b,3,i.val,j.val) :: xs) = _
    rw [ih ok,nodes,List.append_assoc,List.singleton_append,Term.verts]
  | link i j t ih =>
    rw [encode,List.reverse_append,List.reverse_singleton,List.singleton_append,List.foldl_cons]
    change (encode Fin.val Fin.val t).reverse.foldl mark
      (m,b :: bs,(b,4,i.val,j.val) :: xs) = _
    rw [ih ok.1,nodes,List.append_assoc,List.singleton_append,Term.verts]

theorem annotate_named {t : Term (Fin n) (Fin k)} (ok : t.Valid) :
    (annotate (named t)).2 = nodes t false := by
  simp only [annotate,mark_named ok,List.append_nil]

end HasseJump.Clique.Slots.Syntax.Orientation
