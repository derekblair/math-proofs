import MathProofs.HasseJump.AnnotationQueries
import MathProofs.HasseJump.CountTemplateCost

/-! # Machine costs with the numerical annotation program supplied

All operations are total on arbitrary numerical packets. For a list
of columns the arithmetic store is built outside the map of readouts.
-/

namespace HasseJump.Clique.Verifier.Sparse.Circuit
open Binary (Word)
open CountProgram CountProgram.Builder
open HasseTreedepth Param

variable {M : CostModel}

theorem pts_selectCells : PTS M fun x : Bool × ℕ × Directory =>
    selectCells x.1 x.2.1 x.2.2 := by
  have bit : PTS M fun x : (Bool × ℕ × Directory) × ℕ × Bool × ℕ =>
      x.1.1 && x.2.2.1 && decide (x.2.2.2 = x.1.2.1) :=
    (PTS.fst.fst'.and' PTS.snd.snd'.fst').and' (PTS.eq' PTS.snd.snd'.snd' PTS.fst.snd'.fst')
  exact PTS.flatMap₂ (F := fun (x : Bool × ℕ × Directory) (e : ℕ × Bool × ℕ) =>
      wire e.1 (x.1 && e.2.1 && decide (e.2.2 = x.2.1)))
    PTS.snd.snd' (PTS.cond' bit (PTS.cons' (PTS.snd.fst'.pair (PTS.const 1))
      (PTS.const [])) (PTS.const []))

theorem pts_relative : PTS M fun x : Plan × Line => relative x.1 x.2 := by
  have n : PTS M fun x : Plan × Line => x.1.length+1 :=
    (PTS.length' PTS.fst).add (PTS.const 1)
  exact PTS.map₂ (F := fun (x : Plan × Line) (e : ℕ × ℕ) =>
    (addr x.1 e.1,addr x.1 e.2)) PTS.snd
    (((pts_up n).sub PTS.snd.fst').pair ((pts_up n).sub PTS.snd.snd'))

theorem pts_ask : PTS M fun x : Packet × ℕ × Word => ask x.1 x.2.1 x.2.2 := by
  have q : PTS M fun x : Packet × ℕ × Word => x.1 := PTS.fst
  have p := (PTS.snd.snd'.pair q.snd'.fst').comp Guarded.pts_strip
  have ok := PTS.le' (PTS.length' PTS.snd.snd') q.fst'
  have l := (ok.pair (PTS.snd.fst'.pair q.snd'.snd')).comp pts_selectCells
  exact ((q.fst'.add (PTS.const 1)).pair (p.pair ((p.pair l).comp pts_relative))).comp
    CountProgram.pts_run

private abbrev View := ℕ × Plan × Bool × Directory × List Word

private theorem pts_view : PTS M fun x : View × ℕ =>
    line x.1.1 x.1.2.2.2.2 (relative x.1.2.1
      (selectCells x.1.2.2.1 x.2 x.1.2.2.2.1)) := by
  have v : PTS M fun x : View × ℕ => x.1 := PTS.fst
  have l := (v.snd'.snd'.fst'.pair (PTS.snd.pair v.snd'.snd'.snd'.fst')).comp pts_selectCells
  have out := (v.snd'.fst'.pair l).comp pts_relative
  exact (v.fst'.pair (v.snd'.snd'.snd'.snd'.pair out)).comp pts_line

theorem pts_columns : PTS M fun x : Packet × Word × List ℕ => columns x.1 x.2.1 x.2.2 := by
  have q : PTS M fun x : Packet × Word × List ℕ => x.1 := PTS.fst
  have p := (PTS.snd.fst'.pair q.snd'.fst').comp Guarded.pts_strip
  have ok := PTS.le' (PTS.length' PTS.snd.fst') q.fst'
  have k := q.fst'.add (PTS.const 1)
  have bank := (k.pair p).comp pts_memory
  have v := k.pair (p.pair (ok.pair (q.snd'.snd'.pair bank)))
  exact (v.pair PTS.snd.snd').comp (PTS.map pts_view)

abbrev Request := Packet × ℕ × Bool × Word

theorem pts_index : PTS M fun x : Request => index x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have n : PTS M fun x : Request => x.1.1 := PTS.fst.fst'
  have call : PTS M fun x : Request × Word => ask x.1.1 x.1.2.1 x.2 :=
    (PTS.fst.fst'.pair (PTS.fst.snd'.fst'.pair PTS.snd)).comp pts_ask
  unfold index
  refine BinaryIndex.pts_run (m := fun x : Request => x.1.1)
    (mode := fun x => x.2.2.1) (arg := fun x => x.2.2.2)
    (ask := fun x => ask x.1.1 x.1.2.1 x.2) n PTS.snd.snd'.fst' PTS.snd.snd'.snd' call ?_
  intro x w _
  exact (ask_length _ _ _).le

end HasseJump.Clique.Verifier.Sparse.Circuit
