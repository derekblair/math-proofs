import MathProofs.HasseJump.ExpressionExteriorRun

/-! # Cost of testing and selecting numerical tapes -/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Coded Slots.Syntax

variable {A : Type} [Code A] {M : CostModel} {P : A → Poset}
  {R : A → Slot} {W : A → Tape}

theorem pts_accepts (d : Bool) (p : PTS M P) (a : PTS M R) (w : PTS M W) :
    PTS M fun z => accepts d (P z) (R z) (W z) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have s := (w.comp Coded.pts_read).fst'
  have col : PTS M fun q : A × ℕ => colour (Coded.read (W q.1)).1 q.2 :=
    ((pts_up s).pair PTS.snd).comp pts_colour
  have mask : PTS M fun z => support (P z).code.N (W z) :=
    PTS.filter₂ (P := fun z i => !decide (colour (Coded.read (W z)).1 i = 0))
      (PTS.range' n) (PTS.eq' col (PTS.const 0)).not'
  have digit := ((pts_up a.snd').pair (col.sub (PTS.const 1))).comp pts_shade
  have addr := ((pts_up (p.pair a.fst')).pair PTS.snd).comp (pts_index d)
  have bit : PTS M fun q : A × ℕ => points d (P q.1) (R q.1) (W q.1) q.2 :=
    PTS.eq' digit (addr.add (PTS.const 1))
  exact (PTS.le' (PTS.length' w) (pts_horizon n)).and' ((pts_eqN mask a.fst').and'
    ((pts_allB a.fst' bit).and' (pts_matchesGraph d (p.comp pts_posetCode) a.snd' w)))

theorem pts_advance (d : Bool) :
    PTS M fun q : Poset × ℕ × List Slot × List Tape =>
      advance d q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let Q := Poset × ℕ × List Slot × List Tape
  have p : PTS M fun q : Q => q.1 := PTS.fst
  have ps : PTS M fun q : Q => candidates q.1.code.N q.2.1 q.2.2.2 :=
    (((p.comp pts_posetCode).comp pts_N).pair
      (PTS.snd.fst'.pair PTS.snd.snd'.snd')).comp pts_candidates
  have kept : PTS M fun q : Q × Slot =>
      (candidates q.1.1.code.N q.1.2.1 q.1.2.2.2).filter (accepts d q.1.1 q.2) :=
    PTS.filter₂ (P := fun q : Q × Slot => accepts d q.1.1 q.2) (pts_up ps)
      (pts_accepts d (pts_up (pts_up p)) PTS.fst.snd' PTS.snd)
  exact PTS.flatMap₂ (F := fun (q : Q) a =>
    pick ((candidates q.1.code.N q.2.1 q.2.2.2).filter (accepts d q.1 a))) PTS.snd.snd'.fst'
    (kept.comp pts_pick)

end HasseJump.Clique.Search.Exterior
