import MathProofs.HasseJump.BagRows
import MathProofs.HasseJump.WitnessRowsCost

/-! # Polynomial row scans on arbitrary bag tapes

The input lists bound the index and distinctness scans. Only the
order determines the number of pairs tested for edge coverage.
-/

namespace HasseJump.Frontier.BagTree
open HasseTreedepth Param Transfer.Traversal.WitnessRows

variable {M : CostModel}

theorem pts_inRange : PTS M fun z : ℕ × Tape => inRange z.1 z.2 := by
  have w : PTS M fun z : ℕ × Tape => z.2 := PTS.snd
  have b : PTS M fun q : (ℕ × Tape) × (Bool × List ℕ) => q.2.2 := PTS.snd.snd'
  exact pts_allB w (pts_allB b (PTS.lt' PTS.snd PTS.fst.fst'.fst'))

theorem pts_cleanRows : PTS M cleanRows := by
  have b : PTS M fun q : Tape × (Bool × List ℕ) => q.2.2 := PTS.snd.snd'
  have ok := pts_avoids b (fun _ i j => decide (i = j)) (PTS.eq' PTS.snd.fst' PTS.snd.snd')
  exact pts_allB PTS.ident ok

theorem pts_covered : PTS M fun z : Poset × Tape => covered z.1 z.2 := by
  have p : PTS M fun z : Poset × Tape => z.1.code := PTS.fst.comp pts_posetCode
  have vs := PTS.range' (p.comp pts_N)
  have g : PTS M fun q : ((Poset × Tape) × ℕ) × ℕ => coverRows q.1.1.1.code :=
    pts_up (pts_up (p.comp pts_coverRows))
  have adj := (pts_entry g PTS.fst.snd' PTS.snd).or' (pts_entry g PTS.snd PTS.fst.snd')
  have w : PTS M fun q : ((Poset × Tape) × ℕ) × ℕ => q.1.1.2 := PTS.fst.fst'.snd'
  have both : PTS M fun q : ((Poset × Tape) × ℕ) × ℕ =>
      q.1.1.2.any fun e => decide (q.1.2 ∈ e.2) && decide (q.2 ∈ e.2) :=
    pts_anyB w
      ((Transfer.pts_member PTS.snd.snd' PTS.fst.fst'.snd').and'
        (Transfer.pts_member PTS.snd.snd' PTS.fst.snd'))
  exact pts_allB vs (pts_allB (pts_up vs) (adj.not'.or' both))

end HasseJump.Frontier.BagTree
