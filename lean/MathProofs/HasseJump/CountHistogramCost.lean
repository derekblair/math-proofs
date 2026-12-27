import MathProofs.HasseJump.CountHistogram

/-! # Costs for the shared memory and score readouts -/

namespace HasseJump.CountProgram.Window
open HasseTreedepth Param Guarded
open Binary (Word)

variable {M : CostModel}

private abbrev Context := ℕ × Plan × Bool × List Word

private theorem pts_readout : PTS M fun x : Context × Flags =>
    line (2*x.1.1+1) x.1.2.2.2 (output x.1.1 x.1.2.1 (screen x.1.2.2.1 x.2)) := by
  have q : PTS M fun x : Context × Flags => x.1 := PTS.fst
  have f := (q.snd'.snd'.fst'.pair PTS.snd).comp pts_screen
  have out := (q.fst'.pair (q.snd'.fst'.pair f)).comp pts_output
  have k := ((PTS.const 2).mul q.fst').add (PTS.const 1)
  exact (k.pair (q.snd'.snd'.snd'.pair out)).comp pts_line

/-- The fold producing the cells occurs before the map of readouts. -/
theorem pts_outputs : PTS M fun x : ℕ × Plan × Bool × List Flags =>
    outputs x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have q : PTS M fun x : ℕ × Plan × Bool × List Flags => x := PTS.ident
  have k := ((PTS.const 2).mul q.fst').add (PTS.const 1)
  have cells := (k.pair q.snd'.fst').comp pts_memory
  have data := q.fst'.pair (q.snd'.fst'.pair (q.snd'.snd'.fst'.pair cells))
  exact (data.pair q.snd'.snd'.snd').comp (PTS.map pts_readout)

theorem pts_histogram : PTS M fun q : Packet × Word => histogram q.1 q.2 := by
  have x : PTS M fun q : Packet × Word => q.1 := PTS.fst
  have p := (PTS.snd.pair x.snd'.snd'.fst').comp pts_strip
  have ok := (PTS.snd.pair x.snd'.fst').comp pts_allows
  exact (x.fst'.pair (p.pair (ok.pair x.snd'.snd'.snd'))).comp pts_outputs

theorem pts_column : PTS M fun q : Packet × ℕ => column q.1 q.2 := by
  have x : PTS M fun q : Packet × ℕ => q.1 := PTS.fst
  have f := PTS.getD' x.snd'.snd'.snd' PTS.snd []
  exact x.fst'.pair (x.snd'.fst'.pair (x.snd'.snd'.fst'.pair f))

theorem pts_indexed : PTS M fun q : Packet × ℕ × Bool × Word =>
    indexed q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  (((PTS.fst.pair PTS.snd.fst').comp pts_column).pair PTS.snd.snd').comp Guarded.pts_index

end HasseJump.CountProgram.Window
