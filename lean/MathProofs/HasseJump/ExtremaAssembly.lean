import MathProofs.HasseJump.ExtremaLines

/-! # Emitting two cells per key of a supplied expression

The future links flow down the expression. Emission proceeds in postorder,
including a copy step for a link already covered by a future rectangle.
-/
namespace HasseJump.Extrema.Program
open Clique CountProgram CountProgram.Builder
open scoped Classical
noncomputable section

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V]

def layout (t : Term V K) (b : Bool) : List (Key (Ink K)) :=
  (keys (pins t.verts (ink t b)) (Fintype.card V)).toList

def linkTest (t : Term V K) (F : Later K) (b : Bool) (i j : K) (u : Key (Ink K)) :
    Test (Ink K) :=
  if F i j then test u else connect (pins t.verts (ink t b)) (b,i) (b,j) (test u)

variable [Nonempty K]

def paintTest (A : Finset V) (c : V → Ink K) (q : Ink K → Ink K) (u : Key (Ink K)) :
    Test (Ink K) :=
  fun s => test u (paint (pins A c) (pins A (q ∘ c)) q s)

def unionLine (l r : Term V K) (b : Bool) (i j : Key (Ink K) → Names) (u : Key (Ink K)) :=
  jointLine (pins l.verts (ink l false)) (pins r.verts (ink r true))
    (layout l false) (layout r true) i j
    (paintTest (l.verts ∪ r.verts) (banks l r) (shift b) u)

variable [Nonempty V]

def initial (t : Term V K) (F : Later K) (b : Bool) (u : Key (Ink K)) :=
  orderLine t.verts (1,0) (1,0) fun f =>
    entry t.verts (ink t b) (active t F) f (test u)

def assemble : Term V K → Later K → Bool → Plan → Batch (Key (Ink K))
  | .empty i, F, b, p =>
    batch p (initial (Term.empty (V := V) i) F b) (layout (Term.empty (V := V) i) b)
  | .leaf x i, F, b, p =>
    batch p (initial (.leaf x i) F b) (layout (.leaf x i) b)
  | .fork l r, F, b, p =>
    let left := assemble l F false p
    let right := assemble r F true left.1
    batch right.1 (unionLine l r b left.2 right.2) (layout (.fork l r) b)
  | .paint i j t, F, b, p =>
    let child := assemble t (pull F (Term.recode i j)) b p
    batch child.1 (fun u => unaryLine (layout t b) child.2
      (paintTest t.verts (ink t b) (rename i j) u)) (layout (.paint i j t) b)
  | .link i j t, F, b, p =>
    let child := assemble t (shadow F i j) b p
    batch child.1 (fun u => unaryLine (layout t b) child.2
      (linkTest t F b i j u)) (layout (.link i j t) b)

end
end HasseJump.Extrema.Program
