import MathProofs.HasseJump.AnnotationReaderBase

/-! # Numerical selection queries with one palette directory

The program receives the directory alongside the palette size, vertex
count, colour list and named tape. All columns and every step of either
walk use the same directory. Recovery builds the strict path matrix from
the tape. Only the optimum solver checks cycles and the index range.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader
open HasseTreedepth Param
open Binary (Word)
open Extrema.Program (top pts_top)
open Slots.Syntax.Shortcut (matrix acyclic pts_matrix pts_acyclic)
noncomputable section

abbrev ColumnsArg := Arg × Word × List ℕ
abbrev MatrixArg := Arg × ℕ × Word
abbrev WalkArg := Arg × ℕ × Bool × Word

def columns (x : ColumnsArg) := x.2.2.map fun j => ask x.1 j x.2.1

def index (q : Arg) (j : ℕ) := BinaryIndex.run (ask q j) (Routes.generate q.2.2).1.length

def source (q : Arg) : Slots.Syntax.Source := (q.2.1,q.2.2.1.1,q.2.2.2)

def rank (x : MatrixArg) :=
  let w := Verifier.scan (Routes.generate x.1.2.2).1 x.2.2
  (index x.1 x.2.1 false w).2

def seek (x : MatrixArg) :=
  let w := (index x.1 x.2.1 true x.2.2).1
  let p := matrix (source x.1)
  let square := Slots.Machine.run (p,project (Routes.generate x.1.2.2).2 w)
  (square,Refinement.finish p square)

def maximum (q : Arg) := top (columns (q,[],List.range (q.2.2.1.1+1)))

def accept (x : Arg × Word) :=
  acyclic (source x.1) && !(BinaryIndex.leBits (ask x.1 (maximum x.1) []) x.2)

def solve (x : Arg × Word) : Answer :=
  bif accept x then
    (true,x.1.2.2.1.1 - 1 - maximum x.1,seek (x.1,maximum x.1,x.2))
  else failure

variable {M : CostModel}

theorem pts_columns : PTS M columns :=
  PTS.map₂ (F := fun (x : ColumnsArg) j => ask x.1 j x.2.1)
    PTS.snd.snd' ((PTS.fst.fst'.pair (PTS.snd.pair PTS.fst.snd'.fst')).comp pts_ask)

theorem pts_index : PTS M fun x : WalkArg => index x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have m : PTS M fun x : WalkArg => (Routes.generate x.1.2.2).1.length :=
    PTS.length' (PTS.fst.snd'.snd'.comp Routes.pts_generate).fst'
  have call : PTS M fun x : WalkArg × Word => ask x.1.1 x.1.2.1 x.2 :=
    (PTS.fst.fst'.pair (PTS.fst.snd'.fst'.pair PTS.snd)).comp pts_ask
  unfold index
  refine BinaryIndex.pts_run (m := fun x : WalkArg => (Routes.generate x.1.2.2).1.length)
    (mode := fun x => x.2.2.1) (arg := fun x => x.2.2.2)
    (ask := fun x => ask x.1.1 x.1.2.1 x.2) m PTS.snd.snd'.fst' PTS.snd.snd'.snd' call ?_
  intro x w _
  exact (ask_length _ _ _).le

theorem pts_source : PTS M source :=
  PTS.snd.fst'.pair (PTS.snd.snd'.fst'.fst'.pair PTS.snd.snd'.snd')

theorem pts_rank : PTS M rank := by
  have x : PTS M fun x : MatrixArg => x := PTS.ident
  have masks := (x.fst'.snd'.snd'.comp Routes.pts_generate).fst'
  have bits := (masks.pair x.snd'.snd').comp Verifier.pts_scan
  exact ((x.fst'.pair (x.snd'.fst'.pair ((PTS.const false).pair bits))).comp pts_index).snd'

theorem pts_seek : PTS M seek := by
  have x : PTS M fun x : MatrixArg => x := PTS.ident
  have bits := ((x.fst'.pair (x.snd'.fst'.pair ((PTS.const true).pair x.snd'.snd'))).comp
    pts_index).fst'
  have addr := (x.fst'.snd'.snd'.comp Routes.pts_generate).snd'
  have flags := PTS.map₂ (F := fun (q : MatrixArg) (i : ℕ) =>
      (index q.1 q.2.1 true q.2.2).1.getD i false) addr
      (PTS.getD' (pts_up bits) PTS.snd false)
  have p := (x.fst'.comp pts_source).comp pts_matrix
  have square := (p.pair flags).comp Slots.Machine.pts_run
  exact square.pair ((p.pair square).comp Refinement.pts_finish)

theorem pts_maximum : PTS M maximum := by
  have js : PTS M fun q : Arg => List.range (q.2.2.1.1+1) :=
    PTS.range' (PTS.snd.snd'.fst'.fst'.add (PTS.const 1))
  exact ((PTS.ident.pair ((PTS.const []).pair js)).comp pts_columns).comp pts_top

theorem pts_accept : PTS M accept := by
  have q : PTS M fun x : Arg × Word => x.1 := PTS.fst
  have num := (q.pair ((q.comp pts_maximum).pair (PTS.const ([] : Word)))).comp pts_ask
  have le := ((num.pair PTS.snd).comp Binary.pts_scan).snd'.snd'
  exact ((q.comp pts_source).comp pts_acyclic).and' le.not'

theorem pts_solve : PTS M solve := by
  have q : PTS M fun x : Arg × Word => x.1 := PTS.fst
  have best := q.comp pts_maximum
  have jumps := (q.snd'.snd'.fst'.fst'.sub (PTS.const 1)).sub best
  have out := (q.pair (best.pair PTS.snd)).comp pts_seek
  exact PTS.cond' pts_accept ((PTS.const true).pair (jumps.pair out)) (PTS.const failure)

end
end HasseJump.Clique.Verifier.Sparse.Dense.Reader
