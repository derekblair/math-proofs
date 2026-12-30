import MathProofs.HasseJump.AnnotationGateRun
import MathProofs.HasseJump.AnnotationUniformReader

/-! # A shared packet without the input expression or the palette book

Keep the grid and the panel area, the program and the final test bits.
The auxiliary data are both routes, the path matrix and a cycle check.
One evaluation at a prefix serves any list of sizes.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates
open HasseTreedepth Param
open Binary (Word)
open Slots.Syntax.Shortcut (matrix acyclic pts_matrix pts_acyclic)
open Extrema.Program (top)
noncomputable section

abbrev Program := (List Key × ℕ) × List Block × Word
abbrev Packet := Program × Routes.Output × PosetCode × Bool

def env (q : Arg) (w : Word) : Context :=
  (q.1,q.2.1,q.2.2.1.2,q.2.2.1.1,(Routes.generate q.2.2).1.length+1,w)

def prepare (q : Arg) : Packet :=
  let e := env q []
  (((keys e,square e.2.2.1),q.2.2.2.map (emit e),q.1.1.2.2),
    Routes.generate q.2.2,matrix (source q),acyclic (source q))

def width (p : Packet) := p.2.1.1.length

def root (p : Packet) (w : Word) : Sheet :=
  let c : Config := (p.1.1,width p+1,w)
  ((p.1.2.1.foldl (step c) (0,[])).2.getD 0 [])

abbrev View := ℕ × Word × Word × Sheet

def view (p : Packet) (w : Word) : View := (width p,p.1.2.2,w,root p w)

def read (v : View) (j : ℕ) :=
  collect (v.1+1) v.2.2.2 fun u =>
    decide (v.2.2.1.length ≤ v.1) && v.2.1.getD u.1 false && decide (u.2 = j)

def ask (p : Packet) (j : ℕ) (w : Word) := read (view p w) j

def columns (x : Packet × Word × List ℕ) :=
  let v := view x.1 x.2.1
  x.2.2.map (read v)

def index (p : Packet) (j : ℕ) := BinaryIndex.run (ask p j) (width p)

def rank (x : Packet × ℕ × Word) :=
  (index x.1 x.2.1 false (Verifier.scan x.1.2.1.1 x.2.2)).2

def seek (x : Packet × ℕ × Word) :=
  let w := (index x.1 x.2.1 true x.2.2).1
  let p := x.1.2.2.1
  let z := Slots.Machine.run (p,project x.1.2.1.2 w)
  (z,Refinement.finish p z)

def maximum (p : Packet) := top (columns (p,[],List.range (p.2.2.1.N+1)))

def accept (x : Packet × Word) :=
  x.1.2.2.2 && !(BinaryIndex.leBits (ask x.1 (maximum x.1) []) x.2)

def solve (x : Packet × Word) : Answer :=
  bif accept x then
    (true,x.1.2.2.1.N - 1 - maximum x.1,seek (x.1,maximum x.1,x.2))
  else failure

theorem ask_length (p : Packet) (j : ℕ) (w : Word) :
    (ask p j w).length = width p + 1 := by
  rw [ask,read,collect_length]
  rfl

theorem root_eq (q : Arg) (w : Word) :
    root (prepare q) w = ((q.2.2.2.foldl (push (env q w)) (0,[])).2.getD 0 []) := by
  have same : emit (env q []) = emit (env q w) := by
    funext a
    rfl
  change (((q.2.2.2.map (emit (env q []))).foldl (step (config (env q w))) (0,[])).2.getD
    0 []) = _
  rw [same,(scan (env q w) q.2.2.2).1]

theorem ask_eq (q : Arg) (j : ℕ) (w : Word) :
    ask (prepare q) j w = Reader.ask q j w := by
  rw [ask,view,root_eq] <;> rfl

theorem columns_eq (q : Arg) (w : Word) (js : List ℕ) :
    columns (prepare q,w,js) = Reader.columns (q,w,js) :=
  congrArg (fun f : ℕ → Word => js.map f) (funext fun j => ask_eq q j w)

theorem index_eq (q : Arg) (j : ℕ) : index (prepare q) j = Reader.index q j := by
  have h : ask (prepare q) j = Reader.ask q j := funext (ask_eq q j)
  rw [index,h] <;> rfl

theorem rank_eq (q : Arg) (j : ℕ) (z : Word) :
    rank (prepare q,j,z) = Reader.rank (q,j,z) := by
  dsimp only [rank,Reader.rank]
  rw [index_eq] <;> rfl

theorem seek_eq (q : Arg) (j : ℕ) (i : Word) :
    seek (prepare q,j,i) = Reader.seek (q,j,i) := by
  dsimp only [seek,Reader.seek]
  rw [index_eq] <;> rfl

theorem maximum_eq (q : Arg) : maximum (prepare q) = Reader.maximum q := by
  unfold maximum Reader.maximum
  rw [columns_eq] <;> rfl

theorem solve_eq (q : Arg) (i : Word) : solve (prepare q,i) = Reader.solve (q,i) := by
  dsimp only [solve,accept,Reader.solve,Reader.accept]
  rw [maximum_eq,ask_eq,seek_eq] <;> rfl

end
end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates
