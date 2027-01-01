import MathProofs.HasseJump.PathBags
import MathProofs.HasseJump.Cost
import MathProofs.HasseTreedepth.Matrices

/-! # Writing the entire path, including times with identical bags -/

namespace HasseJump.PathBags
open HasseTreedepth Param

abbrev Data := ℕ × List ℕ × List ℕ

theorem pts_emit {M : CostModel} : PTS M fun z : Data => emit z.1 z.2.1 z.2.2 := by
  have lo : PTS M fun z : Data => z.2.1 := PTS.snd.fst'
  have times := PTS.range' ((pts_maxList lo).add (PTS.const 1))
  have vertices : PTS M fun z : Data × ℕ => List.range z.1.1 := PTS.range' PTS.fst.fst'
  have a : PTS M fun z : (Data × ℕ) × ℕ => z.1.1.2.1.getD z.2 0 :=
    PTS.getD' PTS.fst.fst'.snd'.fst' PTS.snd 0
  have b : PTS M fun z : (Data × ℕ) × ℕ => z.1.1.2.2.getD z.2 0 :=
    PTS.getD' PTS.fst.fst'.snd'.snd' PTS.snd 0
  have one := PTS.filter₂ (P := fun z : Data × ℕ => active z.1.2.1 z.1.2.2 z.2)
    vertices ((PTS.le' a PTS.fst.snd').and' (PTS.le' PTS.fst.snd' b))
  exact PTS.map₂ (F := fun z : Data => fun i =>
    (List.range z.1).filter (active z.2.1 z.2.2 i)) times one

end HasseJump.PathBags
