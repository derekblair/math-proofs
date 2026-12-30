import MathProofs.HasseJump.ThinPathBags

/-! # Machine costs of the numerical path and the two height-two inputs -/

namespace HasseJump.Thin.Grid
open HasseTreedepth Param SixCycle

variable {M : CostModel}

private theorem pts_stop {A : Type} [Code A] {G : A → RawGrid} {R : A → Raw} {V : A → ℕ}
    (g : PTS M G) (r : PTS M R) (v : PTS M V) :
    PTS M fun a => stopCode (begins (G a).1) (endsAt (G a).1 (G a).2.1) (R a) (V a) := by
  have i := v.div (PTS.const 2)
  have coreSize := ((PTS.const 2).mul g.fst').add (PTS.const 1)
  have setNo := ((i.sub coreSize).div (PTS.const 2)).div g.fst'
  have last := PTS.cond' (PTS.lt' i coreSize) g.snd'.fst' setNo
  have a := PTS.length' r.snd'
  exact PTS.cond' (PTS.lt' i r.fst') ((last.mul (a.add (PTS.const 1))).add a)
    (pts_start g.fst' r v)

theorem pts_stops : PTS M stops :=
  PTS.map₂ (F := fun x : Grid =>
      stopCode (begins x.raw.1) (endsAt x.raw.1 x.raw.2.1) x.build.raw)
    (PTS.range' (pts_target.comp pts_N))
    (pts_stop (pts_up Grid.pts_raw) (pts_up (pts_build.comp SixCycle.pts_raw)) PTS.snd)

private theorem pts_emit {A : Type} [Code A] {n : A → ℕ} {lo hi : A → List ℕ}
    (size : PTS M n) (start : PTS M lo) (stop : PTS M hi) :
    PTS M fun a => PathBags.emit (n a) (lo a) (hi a) :=
  (size.pair (start.pair stop)).comp PathBags.pts_emit

theorem pts_bags : PTS M bags :=
  pts_emit (n := fun x : Grid => x.build.target.N) (pts_target.comp pts_N) pts_times pts_stops

theorem pts_plain : PTS M fun x : Grid => x.build.reduce :=
  pts_build.comp SixCycle.pts_reduce

theorem pts_withPath : PTS M withPath :=
  (pts_plain.pair pts_bags).recode fun _ => rfl

theorem path_size : PolyIn (fun x : Grid => csize x.withPath + 1) size :=
  (PolyIn.comp (f := fun x : Grid => x) (pts_withPath (M := treeModel)).2 Grid.input_size).add
    (PolyIn.const 1)

end HasseJump.Thin.Grid
