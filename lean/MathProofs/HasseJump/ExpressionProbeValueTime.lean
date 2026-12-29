import MathProofs.HasseJump.ExpressionProbeStackTime

/-! # Time to recover a side from terminal values

Keep the prescribed vertices. For each other name, test whether
forcing it outside raises the optimum. The cost includes generating
the extended terminal list in the original order of the names.
-/

namespace HasseJump.Clique.Search.Probe.Numeric
open HasseTreedepth Param
open Frontier.Transfer (pts_member)

abbrev Value := Poset × List ℕ × List ℕ → ℕ

def reconstruct (f : Value) (q : Poset × List ℕ × List ℕ) : List ℕ :=
  (List.range q.1.code.N).filter fun x =>
    decide (x ∈ q.2.2 ∨ f q < f (q.1,merge q.1.code.N [x] q.2.1,q.2.2))

theorem pts_reconstruct {M : CostModel} {f : Value} (cost : PTS M f) :
    PTS M (reconstruct f) := by
  let Q := Poset × List ℕ × List ℕ
  have names : PTS M fun q : Q => List.range q.1.code.N :=
    PTS.range' ((PTS.fst.comp pts_posetCode).comp pts_N)
  have extended : PTS M fun z : Q × ℕ => merge z.1.1.code.N [z.2] z.1.2.1 :=
    Frontier.pts_listing (pts_up names)
      (PTS.append' (PTS.cons' PTS.snd (PTS.const [])) PTS.fst.snd'.fst')
  have forced : PTS M fun z : Q × ℕ =>
      f (z.1.1,merge z.1.1.code.N [z.2] z.1.2.1,z.1.2.2) :=
    (PTS.fst.fst'.pair (extended.pair PTS.fst.snd'.snd')).comp cost
  have prescribed : PTS M fun z : Q × ℕ => decide (z.2 ∈ z.1.2.2) :=
    pts_member PTS.fst.snd'.snd' PTS.snd
  refine PTS.filter₂ (P := fun (q : Q) x =>
    decide (x ∈ q.2.2 ∨ f q < f (q.1,merge q.1.code.N [x] q.2.1,q.2.2))) names ?_
  refine (prescribed.or' (PTS.lt' (pts_up cost) forced)).of_eq fun _ => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.or_eq_true]

end HasseJump.Clique.Search.Probe.Numeric
