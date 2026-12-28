import MathProofs.HasseJump.BagFoldCost
import MathProofs.HasseJump.BagScan

/-! # Three Boolean fields and one stack cell per pending subtree -/

namespace HasseJump.Frontier.BagTree
open HasseTreedepth Param

theorem signal_size (s : Signal) : csize s ≤ 8 := by
  change csize s.1 + (csize s.2.1 + csize s.2.2 + 1) + 1 ≤ 8
  have := csize_bool_le s.1
  have := csize_bool_le s.2.1
  have := csize_bool_le s.2.2
  omega

theorem scan_size (i : ℕ) (w : Tape) : csize (scan i w) ≤ 9 * w.length + 4 := by
  have h := reduceTape_size (leafAt i) (forkAt i) (tipSignal false) signal_size w
  unfold scan
  omega

variable {M : CostModel}

theorem pts_leafAt : PTS M fun q : ℕ × List ℕ => leafAt q.1 q.2 := by
  have h : PTS M fun q : ℕ × List ℕ => decide (q.1 ∈ q.2) :=
    Transfer.pts_member PTS.snd PTS.fst
  exact h.pair (h.pair (PTS.const true))

theorem pts_forkAt : PTS M fun q : ℕ × List ℕ × Signal × Signal =>
    forkAt q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have h : PTS M fun q : ℕ × List ℕ × Signal × Signal => decide (q.1 ∈ q.2.1) :=
    Transfer.pts_member PTS.snd.fst' PTS.fst
  have l : PTS M fun q : ℕ × List ℕ × Signal × Signal => q.2.2.1 := PTS.snd.snd'.fst'
  have r : PTS M fun q : ℕ × List ℕ × Signal × Signal => q.2.2.2 := PTS.snd.snd'.snd'
  have u := l.snd'.fst'
  have v := r.snd'.fst'
  have join := PTS.cond' h ((u.not'.or' l.fst').and' (v.not'.or' r.fst')) (u.and' v).not'
  exact h.pair (((h.or' u).or' v).pair ((l.snd'.snd'.and' r.snd'.snd').and' join))

theorem pts_scan : PTS M fun q : ℕ × Tape => scan q.1 q.2 :=
  pts_reduceTape (tipOp := leafAt) (forkOp := forkAt) (tipSignal false)
    signal_size pts_leafAt pts_forkAt

theorem pts_shapeBit : PTS M shapeBit :=
  (((PTS.const 0).pair PTS.ident).comp pts_scan).comp pts_singleRoot

theorem pts_allConnected : PTS M fun q : ℕ × Tape => allConnected q.1 q.2 := by
  have s : PTS M fun q : (ℕ × Tape) × ℕ => scan q.2 q.1.2 :=
    (PTS.snd.pair PTS.fst.snd').comp pts_scan
  have t := PTS.getD' s.snd' (PTS.const 0) (tipSignal false)
  exact pts_allB (PTS.range' PTS.fst) (t.snd'.fst'.and' t.snd'.snd')

end HasseJump.Frontier.BagTree
