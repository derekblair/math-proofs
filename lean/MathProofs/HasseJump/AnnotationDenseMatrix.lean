import MathProofs.HasseJump.AnnotationDenseQuery

/-! # Matrix operations without a numerical packet

The dimension, palette list and named tape determine the prefix
counter. Only list recovery uses the order as an additional input.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense
open HasseTreedepth Param
open Binary (Word value)
open Extrema.Program (top pts_top)
noncomputable section

variable {k : ℕ} [NeZero k] {M : CostModel}

theorem pts_root : PTS M fun x : Input k × Word => root x.1 x.2 := by
  have q : PTS M fun x : Input k × Word => x.1 := PTS.fst
  have m := q.comp pts_width
  have d := m.add (PTS.const 1)
  have e := q.snd'.fst'.pair (q.fst'.pair (d.pair PTS.snd))
  have s := (e.pair q.snd'.snd').comp pts_stack
  exact d.pair ((PTS.le' (PTS.length' PTS.snd) m).pair (PTS.getD' s.snd' (PTS.const 0) []))

omit [NeZero k] in
theorem pts_read : PTS M fun x : Root k × ℕ => read x.1 x.2 := by
  refine pts_collect (test := fun (x : Root k × ℕ) (u : Row (Fin k)) =>
    x.1.2.1 && pass u.1 && decide (u.2 = x.2)) PTS.fst.fst' PTS.fst.snd'.snd' ?_
  exact (PTS.fst.fst'.snd'.fst'.and' (PTS.snd.fst'.comp pts_pass)).and'
    (PTS.eq' PTS.snd.snd' PTS.fst.snd')

theorem pts_ask : PTS M fun x : Input k × ℕ × Word => ask x.1 x.2.1 x.2.2 :=
  (((PTS.fst.pair PTS.snd.snd').comp pts_root).pair PTS.snd.fst').comp pts_read

theorem pts_columns : PTS M fun x : Input k × Word × List ℕ => columns x.1 x.2.1 x.2.2 :=
  (((PTS.fst.pair PTS.snd.fst').comp pts_root).pair PTS.snd.snd').comp (PTS.map pts_read)

abbrev Walk (k : ℕ) := Input k × ℕ × Bool × Word

theorem pts_index : PTS M fun x : Walk k => index x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have m : PTS M fun x : Walk k => width x.1 := PTS.fst.comp pts_width
  have call : PTS M fun x : Walk k × Word => ask x.1.1 x.1.2.1 x.2 :=
    (PTS.fst.fst'.pair (PTS.fst.snd'.fst'.pair PTS.snd)).comp pts_ask
  unfold index
  refine BinaryIndex.pts_run (m := fun x : Walk k => width x.1)
    (mode := fun x => x.2.2.1) (arg := fun x => x.2.2.2)
    (ask := fun x => ask x.1.1 x.1.2.1 x.2) m PTS.snd.snd'.fst' PTS.snd.snd'.snd' call ?_
  intro x w _
  exact (ask_length _ _ _).le

abbrev RankArg (k : ℕ) := Input k × ℕ × Word
abbrev SeekArg (k : ℕ) := Input k × ℕ × PosetCode × Word
abbrev BestArg (k : ℕ) := Input k × PosetCode × Word

def rank (x : RankArg k) :=
  let w := Verifier.scan (Routes.generate (route x.1)).1 x.2.2
  (index x.1 x.2.1 false w).2

def seek (x : SeekArg k) :=
  let w := (index x.1 x.2.1 true x.2.2.2).1
  let p := x.2.2.1
  let square := Slots.Machine.run (p,project (Routes.generate (route x.1)).2 w)
  (square,Refinement.finish p square)

def maximum (q : Input k) := top (columns q [] (List.range (q.1+1)))

def optimal (x : BestArg k) := seek (x.1,maximum x.1,x.2)

theorem pts_rank : PTS M (rank (k := k)) := by
  have x : PTS M fun x : RankArg k => x := PTS.ident
  have masks := ((x.fst'.comp pts_route).comp Routes.pts_generate).fst'
  have bits := (masks.pair x.snd'.snd').comp pts_scan
  exact ((x.fst'.pair (x.snd'.fst'.pair ((PTS.const false).pair bits))).comp pts_index).snd'

theorem pts_seek : PTS M (seek (k := k)) := by
  have x : PTS M fun x : SeekArg k => x := PTS.ident
  have bits := ((x.fst'.pair (x.snd'.fst'.pair ((PTS.const true).pair x.snd'.snd'.snd'))).comp
    pts_index).fst'
  have addr := ((x.fst'.comp pts_route).comp Routes.pts_generate).snd'
  have flags := PTS.map₂ (F := fun (q : SeekArg k) (i : ℕ) =>
      (index q.1 q.2.1 true q.2.2.2).1.getD i false) addr
      (PTS.getD' (pts_up bits) PTS.snd false)
  have p := x.snd'.snd'.fst'
  have square := (p.pair flags).comp Slots.Machine.pts_run
  exact square.pair ((p.pair square).comp Refinement.pts_finish)

theorem pts_maximum : PTS M (maximum (k := k)) := by
  have js : PTS M fun q : Input k => List.range (q.1+1) :=
    PTS.range' (PTS.fst.add (PTS.const 1))
  exact ((PTS.ident.pair ((PTS.const []).pair js)).comp pts_columns).comp pts_top

theorem pts_optimal : PTS M (optimal (k := k)) :=
  (PTS.fst.pair ((PTS.fst.comp pts_maximum).pair PTS.snd)).comp pts_seek

end
end HasseJump.Clique.Verifier.Sparse.Dense
