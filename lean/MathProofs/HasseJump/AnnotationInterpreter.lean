import MathProofs.HasseJump.AnnotationBook

/-! # One postorder fold for all palettes

Only the two constant literal domains (unit and flag pairs) are built
into the machine. The other choices and the grid come from the book.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader
open Binary (Word)
open CountProgram.Guarded (allows)
open Circuit (guardBits)
open Slots.Syntax (OpCode Tape)
noncomputable section

abbrev Data := ℕ × Routes.Input
abbrev Arg := Book × Data
abbrev Key := ℕ × ℕ
abbrev Sheet := Entries Key
abbrev Pile := ℕ × List Sheet
abbrev Context := Book × ℕ × List ℕ × ℕ × ℕ × Word

def data {k : ℕ} (q : Dense.Input k) : Data := (k,Dense.route q)

def square (cs : List ℕ) := cs.length * cs.length

def bits (b : Book) (cs : List ℕ) (p : ℕ) :=
  (cs.product cs).map fun ij => bit b p ij.1 ij.2

def choices (b : Book) (cs : List ℕ) (w : Word) (o : ℕ) : Entries ℕ :=
  b.1.1.2.map fun p => (p,[allows w (guardBits o (bits b cs p))])

def mergeKey (b : Book) (z : (Key × Key) × ℕ × ℕ) : Key :=
  (unite b z.1.1.1 z.1.2.1 z.2.1 z.2.2,z.1.1.2 + z.1.2.2)

def mergeSheets (b : Book) (cs : List ℕ) (w : Word) (o d : ℕ) (u v : Sheet) :=
  let panels := cross d (choices b cs w o) (choices b cs w (o + square cs))
  send (cross d (cross d u v) panels) (mergeKey b)

def tint (k i : ℕ) := (List.range k).getD i 0

def transform (t : Cube) (i j : ℕ) (x : Key) : Key := (triple t i j x.1,x.2)

def propose (e : Context) (s : Pile) (a : OpCode) : Sheet :=
  let b := e.1
  let i := tint e.2.1 a.2.1
  let j := tint e.2.1 a.2.2
  let r := s.2.getD 0 []
  let w := e.2.2.2.2.2
  bif decide (a.1 = 0) then literals w s.1 (fun _ : Unit => [])
    (fun _ => (b.1.2.1,0)) else
  bif decide (a.1 = 1) then literals w s.1 Counter.leafBits
    (fun x => (flag b i x,x.2.toNat)) else
  bif decide (a.1 = 2) then mergeSheets b e.2.2.1 w s.1 e.2.2.2.2.1 (s.2.getD 1 []) r else
  bif decide (a.1 = 3) then send r (transform b.2.2.1.1 i j) else
  send r (transform b.2.2.1.2 i j)

def keys (e : Context) := e.1.1.1.1.product (List.range (e.2.2.2.1+1))

def keep (fs : List Sheet) (tag : ℕ) :=
  bif decide (tag ≤ 1) then fs else
  bif decide (tag = 2) then fs.tail.tail else fs.tail

def push (e : Context) (s : Pile) (a : OpCode) : Pile :=
  (s.1 + delta (square e.2.2.1) a.1,
    pack e.2.2.2.2.1 (keys e) (propose e s a) :: keep s.2 a.1)

def ask (x : Arg) (j : ℕ) (w : Word) : Word :=
  let m := (Routes.generate x.2.2).1.length
  let e : Context := (x.1,x.2.1,x.2.2.1.2,x.2.2.1.1,m+1,w)
  let s := x.2.2.2.foldl (push e) (0,[])
  collect (m+1) (s.2.getD 0 []) fun u =>
    decide (w.length ≤ m) && x.1.1.2.2.getD u.1 false && decide (u.2 = j)

theorem ask_length (x : Arg) (j : ℕ) (w : Word) :
    (ask x j w).length = (Routes.generate x.2.2).1.length + 1 := by
  simp only [ask,collect_length]

end
end HasseJump.Clique.Verifier.Sparse.Dense.Reader
