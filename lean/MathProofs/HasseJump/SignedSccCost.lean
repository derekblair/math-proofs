import MathProofs.HasseJump.SignedSccReach
import MathProofs.HasseJump.SignedKernelCost

/-! # Polynomial time and written size for strong component numbers

The scans use numerical names throughout. No component partition,
width bound or expression is required on input.
-/

namespace HasseJump.Clique.Active.Scc
open HasseTreedepth Param CountProgram
open Targets (Source)

variable {M : CostModel}

theorem pts_step : PTS M fun q : Source × ℕ × ℕ => step q.1 q.2.1 q.2.2 := by
  have x : PTS M fun q : Source × ℕ × ℕ => q.1 := PTS.fst
  have i : PTS M fun q : Source × ℕ × ℕ => q.2.1 := PTS.snd.fst'
  have j : PTS M fun q : Source × ℕ × ℕ => q.2.2 := PTS.snd.snd'
  have lt := pts_entry ((x.fst'.comp pts_posetCode).comp pts_rowsOf) i j
  exact (PTS.eq' i j).or' (lt.or' (pts_usable x j i))

theorem pts_reaches : PTS M fun q : Source × ℕ × ℕ => reaches q.1 q.2.1 q.2.2 := by
  have bit : PTS M fun q : Refinement.Args (Source × ℕ × ℕ) =>
      step q.1.1 q.2.1 q.2.2 := (PTS.fst.fst'.pair PTS.snd).comp pts_step
  have n : PTS M fun q : Source × ℕ × ℕ => q.1.1.code.N :=
    (PTS.fst.fst'.comp pts_posetCode).comp pts_N
  exact StrictPath.pts_cell (R := fun q : Source × ℕ × ℕ => step q.1)
    bit n PTS.snd.fst' PTS.snd.snd'

theorem pts_past : PTS M fun q : Source × ℕ => past q.1 q.2 := by
  have bit : PTS M fun q : (Source × ℕ) × ℕ => reaches q.1.1 q.2 q.1.2 :=
    (PTS.fst.fst'.pair (PTS.snd.pair PTS.fst.snd')).comp pts_reaches
  exact PTS.filter₂ (P := fun (q : Source × ℕ) j => reaches q.1 j q.2)
    (pts_up pts_vertices) bit

theorem pts_block : PTS M fun q : Source × ℕ => block q.1 q.2 := by
  have left : PTS M fun q : (Source × ℕ) × ℕ => reaches q.1.1 q.2 q.1.2 :=
    (PTS.fst.fst'.pair (PTS.snd.pair PTS.fst.snd')).comp pts_reaches
  have right : PTS M fun q : (Source × ℕ) × ℕ => reaches q.1.1 q.1.2 q.2 :=
    (PTS.fst.fst'.pair (PTS.fst.snd'.pair PTS.snd)).comp pts_reaches
  exact PTS.filter₂ (P := fun (q : Source × ℕ) j => reaches q.1 j q.2 && reaches q.1 q.2 j)
    (pts_up pts_vertices) (left.and' right)

theorem pts_label : PTS M fun q : Source × ℕ => label q.1 q.2 := by
  have n : PTS M fun q : Source × ℕ => q.1.1.code.N :=
    (PTS.fst.fst'.comp pts_posetCode).comp pts_N
  exact ((PTS.length' pts_past).mul n).add (pts_maxList pts_block)

end HasseJump.Clique.Active.Scc
