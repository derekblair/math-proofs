import MathProofs.HasseJump.BuildSchedule

/-! # Cost of constructing the forest and schedule -/
namespace HasseJump.ForestSchedule
open HasseTreedepth Param Refinement
variable {M : CostModel} {A : Type} [Code A]

theorem pts_relation {Q : A → Data} {X Y : A → ℕ} (hq : PTS M Q)
    (hx : PTS M X) (hy : PTS M Y) : PTS M fun a => relation (Q a) (X a) (Y a) := by
  have h : PTS M fun q : Args A => step (Q q.1) q.2.1 q.2.2 :=
    (PTS.eq' PTS.snd.fst' PTS.snd.snd').or'
      (pts_entry (pts_up hq.snd'.fst') PTS.snd.fst' PTS.snd.snd')
  have a := PTS.getD' hq.fst' hx 0
  have b := PTS.getD' hq.fst' hy 0
  have f := pts_flood (p := fun x => step (Q x)) h hq.snd'.snd' b
  exact (pts_anyB f (PTS.eq' PTS.snd (pts_up a))).and'
    ((PTS.eq' a b).not'.or' (PTS.lt' hx hy).not')

theorem pts_build : PTS M build := by
  let l := fun q : Data => List.range q.1.length
  have hl : PTS M l := PTS.range' (PTS.length' PTS.fst)
  have desc : PTS M fun q : Data => order (l q) (relation q) :=
    pts_sort (p := fun q a x => relation q x a)
      (pts_relation PTS.fst PTS.snd.snd' PTS.snd.fst') hl hl
  have asc : PTS M fun q : Data => order (l q) (flip (relation q)) :=
    pts_sort (p := relation) (pts_relation PTS.fst PTS.snd.fst' PTS.snd.snd') hl hl
  have p : PTS M fun q : Data × ℕ => path (l q.1) (relation q.1) q.2 :=
    PTS.filter₂ (pts_up asc) ((pts_relation PTS.fst.fst' PTS.fst.snd' PTS.snd).and'
      (PTS.eq' PTS.fst.snd' PTS.snd).not')
  have ptr : PTS M fun q : Data × ℕ => parentId (path (l q.1) (relation q.1) q.2) :=
    PTS.getD' (PTS.map₂ p (PTS.snd.add (PTS.const 1)))
      ((PTS.length' p).sub (PTS.const 1)) 0
  exact (PTS.map₂ hl ptr).pair (PTS.map₂ desc (PTS.snd.pair p))
end HasseJump.ForestSchedule
