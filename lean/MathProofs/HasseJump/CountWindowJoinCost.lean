import MathProofs.HasseJump.CountWindowJoin

/-! # Cost of testing signed pairs and emitting their fork terms -/

namespace HasseJump.CountProgram.Window.Catalog
open HasseTreedepth Param

variable {M : CostModel} {A : Type} [Code A]

private theorem pts_single {x : A → Named} (p : PTS M x) :
    PTS M fun a => [zeroScore (x a)] :=
  PTS.cons' ((p.fst'.fst'.pair (PTS.const ([] : Binary.Word))).pair p.snd') (PTS.const [])

private theorem pts_pairLine {b c e : A → List ℕ} {r : A → Key} {x y : A → Named}
    (hb : PTS M b) (hc : PTS M c) (he : PTS M e) (row : PTS M r)
    (left : PTS M x) (right : PTS M y) :
    PTS M fun a => pairLine (b a) (c a) (e a) (r a) (x a) (y a) := by
  have total := Scores.pts_plus left.fst'.snd' right.fst'.snd'
  have test := (total.pair row.snd').comp Scores.pts_equal
  have line := Targets.pts_joinLine hb hc he (pts_single left) (pts_single right)
    (row.fst'.pair (PTS.const ([] : Binary.Word)))
  exact PTS.cond' test line (PTS.const [])

theorem pts_joinLine {b c e : A → List ℕ} {xs ys : A → List Named} {r : A → Key}
    (hb : PTS M b) (hc : PTS M c) (he : PTS M e) (left : PTS M xs)
    (right : PTS M ys) (row : PTS M r) :
    PTS M fun x => joinLine (b x) (c x) (e x) (xs x) (ys x) (r x) := by
  refine PTS.flatMap₂ (F := fun a x =>
    (ys a).flatMap (pairLine (b a) (c a) (e a) (r a) x)) left ?_
  exact PTS.flatMap₂ (F := fun q : A × Named =>
    pairLine (b q.1) (c q.1) (e q.1) (r q.1) q.2) (pts_up right)
    (pts_pairLine (pts_up (pts_up hb)) (pts_up (pts_up hc)) (pts_up (pts_up he))
      (pts_up (pts_up row)) PTS.fst.snd' PTS.snd)

end HasseJump.CountProgram.Window.Catalog
