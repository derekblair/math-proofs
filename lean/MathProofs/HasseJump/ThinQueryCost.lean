import MathProofs.HasseJump.ThinQuery
import MathProofs.HasseJump.ThinInputCost
import MathProofs.HasseJump.LinearTapeCost
import MathProofs.HasseJump.SixCycleCost

/-! # Cost of preparing the height-two matrix and its linear expression -/

namespace HasseJump.Thin.Grid
open HasseTreedepth Param Clique SixCycle

variable {M : CostModel} {A : Type} [Code A] {Q V : A → ℕ}

private theorem pts_begins (q : PTS M Q) (i : PTS M V) :
    PTS M fun a => begins (Q a) (V a) := by
  have n := ((PTS.const 2).mul q).add (PTS.const 1)
  exact PTS.cond' (PTS.lt' i n) (PTS.const 0) (((i.sub n).div (PTS.const 2)).div q)

private theorem pts_reuse (q : PTS M Q) (i : PTS M V) :
    PTS M fun a => reuse (Q a) (V a) := by
  have n := ((PTS.const 2).mul q).add (PTS.const 1)
  have r := ((i.sub n).div (PTS.const 2)).mod q
  exact PTS.cond' (PTS.lt' i n) i
    ((n.add ((PTS.const 2).mul r)).add ((i.sub n).mod (PTS.const 2)))

private theorem pts_later (l : PTS M Q) (u : PTS M V) :
    PTS M fun a => max (Q a) (V a) :=
  (l.add (u.sub l)).of_eq fun _ => by omega

private theorem pts_start {R : A → Raw} (q : PTS M Q) (r : PTS M R) (v : PTS M V) :
    PTS M fun a => startCode (begins (Q a)) (R a) (V a) := by
  have i := v.div (PTS.const 2)
  have k := (i.sub r.fst').div (PTS.const 2)
  have e := PTS.getD' r.snd' k (0,0)
  have span := (PTS.length' r.snd').add (PTS.const 1)
  have mx := pts_later (pts_begins q e.fst') (pts_begins q e.snd')
  exact PTS.cond' (PTS.lt' i r.fst') ((pts_begins q i).mul span) ((mx.mul span).add k)

private theorem pts_colour {N : A → ℕ} (q : PTS M Q) (n : PTS M N) (v : PTS M V) :
    PTS M fun a => colourCode (4*Q a+1) (reuse (Q a)) (N a) (V a) := by
  have i := v.div (PTS.const 2)
  have b := v.mod (PTS.const 2)
  have k := ((PTS.const 4).mul q).add (PTS.const 1)
  have j := (i.sub n).mod (PTS.const 2)
  have old := ((PTS.const 1).add ((PTS.const 2).mul (pts_reuse q i))).add b
  have fresh := (((PTS.const 1).add ((PTS.const 2).mul k)).add ((PTS.const 2).mul j)).add b
  exact PTS.cond' (PTS.lt' i n) old fresh

theorem pts_target : PTS M fun x : Grid => x.build.target :=
  (pts_build.comp SixCycle.pts_reduce).recode fun _ => rfl

theorem pts_times : PTS M times :=
  PTS.map₂ (F := fun x : Grid => startCode (begins x.raw.1) x.build.raw)
    (PTS.range' (pts_target.comp pts_N))
    (pts_start (pts_up Grid.pts_raw.fst') (pts_up (pts_build.comp SixCycle.pts_raw)) PTS.snd)

theorem pts_colours : PTS M colours :=
  PTS.map₂ (F := fun x : Grid => colourCode (4*x.raw.1+1) (reuse x.raw.1) x.build.n)
    (PTS.range' (pts_target.comp pts_N))
    (pts_colour (pts_up Grid.pts_raw.fst')
      (pts_up (pts_build.comp SixCycle.pts_raw).fst') PTS.snd)

theorem pts_program : PTS M program :=
  (pts_target.pair (pts_times.pair pts_colours)).comp Sweep.pts_tape

theorem pts_query (d : Bool) : PTS M fun x : Grid => x.query d := by
  have k : PTS M fun x : Grid => 8*x.q+7 :=
    ((PTS.const 8).mul Grid.pts_raw.fst').add (PTS.const 7)
  exact (pts_target.pair (k.pair pts_program)).recode fun _ => rfl

end HasseJump.Thin.Grid
