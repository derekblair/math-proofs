import MathProofs.HasseJump.SlotBanks
import MathProofs.HasseJump.SlotAtomic

/-! # The numerical request for one instruction

The child frames contain only starting offsets and occupied colours.
Each output block includes the tags to use if this is the last node.
The palette check bounds the stored frames on malformed inputs too.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema Extrema.Program CountProgram CountProgram.Builder Finset
open scoped Classical
noncomputable section

abbrev Frame := ℕ × List ℕ
abbrev Job := ℕ × ℕ × Node × Frame × Frame
abbrev Piece := List ℕ × Block
abbrev Rules := ℕ × Job → Piece

def ports (s : Finset ℕ) (b : Bool) : Pins :=
  s.image (Prod.mk b) ×ˢ (univ : Finset Bool)

def outputSet (o : OpCode) (l r : Finset ℕ) : Finset ℕ :=
  if o.1 = 0 then ∅ else if o.1 = 1 then {o.2.1} else
  if o.1 = 2 then l ∪ r else if o.1 = 3 then l.image (Term.recode o.2.1 o.2.2) else l

def changeTest (X Y : Pins) (q : Colour → Colour) (u : Row) : Extrema.Test Colour :=
  fun s => test u (paint X Y q s)

def instructions (n : ℕ) (a : Node) (l r : Frame) (Z : Pins) (u : Row) : Line :=
  let b := a.1
  let o := a.2
  let X := ports l.2.toFinset (if o.1 = 2 then false else b)
  let Y := ports r.2.toFinset true
  let xs := order X n
  let ys := order Y n
  let i := locate l.1 xs
  let j := locate r.1 ys
  if o.1 < 2 then atom Z o.1 u else
  if o.1 = 2 then sortedLine (jointLine X Y xs ys i j (changeTest (X ∪ Y) Z (shift b) u)) else
  if o.1 = 3 then unaryLine xs i (changeTest X Z (rename o.2.1 o.2.2) u) else
  unaryLine xs i (connect X (b,o.2.1) (b,o.2.2) (test u))

def make (n m : ℕ) (a : Node) (l r : Frame) : Piece :=
  let s := outputSet a.2 l.2.toFinset r.2.toFinset
  let Z := ports s a.1
  (listing s,block m (order Z n) (instructions n a l r Z))

def rules : Rules := fun (k,n,m,a,l,r) =>
  if outputSet a.2 l.2.toFinset r.2.toFinset ⊆ range k then make n m a l r else ([],[],[])

end

def emptyFrame : Frame := (0,[])

abbrev State := Plan × List Frame × Tags

def request (n : ℕ) (s : State) (a : Node) : Job :=
  let z := s.2.1
  let forked := decide (a.2.1 = 2)
  (n,s.1.length,a,z.getD (bif forked then 1 else 0) emptyFrame,z.getD 0 emptyFrame)

def commit (s : State) (a : Node) (u : Piece) : State :=
  let z := s.2.1
  let tail := bif decide (a.2.1 < 2) then z else
    bif decide (a.2.1 = 2) then z.tail.tail else z.tail
  (s.1 ++ u.2.1,(s.1.length,u.1) :: tail,u.2.2)

def step (f : Rules) (k n : ℕ) (s : State) (a : Node) :=
  commit s a (f (k,request n s a))

def run (f : Rules) (k n : ℕ) (xs : List Node) : Packet :=
  let s := xs.foldl (step f k n) ([],[],[])
  bif decide (n = 0) then (0,[],[(0,0)]) else (n,s.1,s.2.2)

def compile (f : Rules) (q : ℕ × Tape) : Packet :=
  let t := annotate q.2
  run f q.1 t.1 t.2

end HasseJump.Clique.Slots.Syntax.Compiler
