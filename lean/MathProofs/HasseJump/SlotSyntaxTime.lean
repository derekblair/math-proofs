import MathProofs.HasseJump.SlotSyntaxBounds
import MathProofs.HasseJump.SlotSyntaxWalk

/-! # Charging the grid, endpoint arithmetic and column choice together -/
namespace HasseJump.Clique.Slots.Syntax
open HasseTreedepth Param
open Binary (Word)
variable {M : CostModel} {solve : Solver} {g : ℕ → ℕ}

theorem pts_corner : PTS M corner :=
  PTS.getD' (PTS.getD' PTS.ident (PTS.const 0) []) (PTS.const 0) []

theorem pts_extract : PTS M extract := by
  have n : PTS M fun q : Results => q.1 := PTS.fst
  have m := ((PTS.const 2).mul n).add (PTS.const 1)
  exact Packed.pts_extractWord ((n.add (PTS.const 1)).mul m) m PTS.snd.fst'
    PTS.snd.snd'.fst' PTS.snd.snd'.snd'

theorem pts_read : PTS M read := by
  have n : PTS M fun q : Results × Column => q.1.1 := PTS.fst.fst'
  have top : PTS M fun q : Results × Column => Extrema.Program.top (corner q.1.2.2.2) :=
    (PTS.fst.snd'.snd'.snd'.comp pts_corner).comp Extrema.Program.pts_top
  exact CountWord.pts_block (((PTS.const 2).mul n).add (PTS.const 1))
    (PTS.cond' PTS.snd.fst' top PTS.snd.snd') (PTS.fst.comp pts_extract)

theorem responses_time (p : Within M (charge g) solve) :
    Within M (charge g) (responses solve) := p.map.map

theorem results_time (p : Within M (charge g) solve) :
    Within M (fun q : Input => csize q + g (q.1.1+2)) (results solve) := by
  have grid := Within.pre (r := fun q : ℕ × List (List Tape) => g q.1)
    pts_requests (responses_time p) (fun q => g (q.1.1+2)) (fun _ => rfl)
  have small (q : Input) : csize q ≤ csize q + g (q.1.1+2) := Nat.le_add_right _ _
  have n : PTS M fun q : Input => q.1.2.1 := PTS.fst.snd'.fst'
  exact (Within.of_pts n small).pair ((Within.of_pts (pts_axis false) small).pair
    ((Within.of_pts (pts_axis true) small).pair grid))

theorem counts_time (p : Within M (charge g) solve) :
    Within M (fun q : Input => csize q + g (q.1.1+2)) (counts solve) := by
  have fields : PTS M fun q : Results => Packed.fields q.1 (extract q) := by
    have n : PTS M fun q : Results => q.1 := PTS.fst
    have m := ((PTS.const 2).mul n).add (PTS.const 1)
    exact PTS.map₂ (F := fun (q : Results) j => CountWord.block (2*q.1+1) j (extract q))
      (PTS.range' (n.add (PTS.const 1))) (CountWord.pts_block (pts_up m) PTS.snd (pts_up pts_extract))
  exact (results_time p).post fields

theorem reply_time (p : Within M (charge g) solve) :
    Within M (fun q : Query × Word => csize q + g (q.1.1.1+2)) (reply solve) := by
  have args : PTS M fun q : Query × Word => (q.1.1,q.2) := PTS.fst.fst'.pair PTS.snd
  have col : PTS M fun q : Query × Word => q.1.2.1 := PTS.fst.snd'.fst'
  have r := Within.pre (r := fun q : Input => g (q.1.1+2))
    args (results_time p) (fun q => g (q.1.1.1+2)) (fun _ => rfl)
  exact (r.pair (Within.of_pts col (fun _ => Nat.le_add_right _ _))).post pts_read

end HasseJump.Clique.Slots.Syntax
