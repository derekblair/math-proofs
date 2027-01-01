import MathProofs.HasseJump.BagRegion

/-! # Cost of the region test, including all ordered pairs in the region -/

namespace HasseJump.Frontier.Exact
open HasseTreedepth Param BagTree

variable {M : CostModel}

theorem pts_insideRows : PTS M fun x : List ℕ × Tape => insideRows x.1 x.2 := by
  have b : PTS M fun q : (List ℕ × Tape) × (Bool × List ℕ) => q.2.2 := PTS.snd.snd'
  exact pts_allB PTS.snd (pts_allB b (Transfer.pts_member PTS.fst.fst'.fst' PTS.snd))

theorem pts_homes : PTS M fun x : List ℕ × Tape => homes x.1 x.2 := by
  have s : PTS M fun q : (List ℕ × Tape) × ℕ => scan q.2 q.1.2 :=
    (PTS.snd.pair PTS.fst.snd').comp pts_scan
  have t := PTS.getD' s.snd' (PTS.const 0) (tipSignal false)
  exact pts_allB PTS.fst (t.snd'.fst'.and' t.snd'.snd')

abbrev RegionInput := Poset × List ℕ × Tape

theorem pts_induced : PTS M fun x : RegionInput => induced x.1 x.2.1 x.2.2 := by
  have p : PTS M fun x : RegionInput => x.1.code := PTS.fst.comp pts_posetCode
  have vs : PTS M fun x : RegionInput => x.2.1 := PTS.snd.fst'
  have g : PTS M fun q : (RegionInput × ℕ) × ℕ => coverRows q.1.1.1.code :=
    pts_up (pts_up (p.comp pts_coverRows))
  have adj := (pts_entry g PTS.fst.snd' PTS.snd).or' (pts_entry g PTS.snd PTS.fst.snd')
  have w : PTS M fun q : (RegionInput × ℕ) × ℕ => q.1.1.2.2 := PTS.fst.fst'.snd'.snd'
  have both : PTS M fun q : (RegionInput × ℕ) × ℕ =>
      q.1.1.2.2.any fun e => decide (q.1.2 ∈ e.2) && decide (q.2 ∈ e.2) :=
    pts_anyB w
      ((Transfer.pts_member PTS.snd.snd' PTS.fst.fst'.snd').and'
        (Transfer.pts_member PTS.snd.snd' PTS.fst.snd'))
  exact pts_allB vs (pts_allB (pts_up vs) (adj.not'.or' both))

theorem pts_regionBit : PTS M fun x : RegionInput => regionBit x.1 x.2.1 x.2.2 := by
  have n : PTS M fun x : RegionInput => x.1.code.N := (PTS.fst.comp pts_posetCode).comp pts_N
  have w : PTS M fun x : RegionInput => x.2.2 := PTS.snd.snd'
  have typed := (w.comp pts_shapeBit).and' ((n.pair w).comp pts_inRange)
  exact typed.and' (((w.comp pts_cleanRows).and' (PTS.snd.comp pts_insideRows)).and'
    ((PTS.snd.comp pts_homes).and' pts_induced))

end HasseJump.Frontier.Exact
