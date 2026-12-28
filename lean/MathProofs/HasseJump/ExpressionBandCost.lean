import MathProofs.HasseJump.ExpressionBandTape
import MathProofs.HasseJump.ExpressionProfileCost
import MathProofs.HasseJump.LinearTapeCost

/-! # Charging the sweep from the order alone

Two nested maxima read the cover matrix. The sweep, representative
selection and expansion all have polynomial time and output size.
-/

namespace HasseJump.Clique.Search.Band
open HasseTreedepth Param

variable {M : CostModel}

theorem pts_graph : PTS M graph := by
  have g : PTS M fun q : Poset => (q.code.N,coverRows q.code) :=
    (pts_posetCode.comp pts_N).pair (pts_posetCode.comp pts_coverRows)
  refine g.recode fun q => ?_
  change enc (q.code.N,rowsOf (coversB q.code.rel)) = enc (q.code.N,coverRows q.code)
  rw [coverRows_eq]

theorem pts_distance : PTS M fun z : (Poset × ℕ) × ℕ => distance z.1.1 z.1.2 z.2 := by
  have g : PTS M fun z : (Poset × ℕ) × ℕ => coverRows z.1.1.code :=
    (PTS.fst.fst'.comp pts_posetCode).comp pts_coverRows
  have i : PTS M fun z : (Poset × ℕ) × ℕ => z.1.2 := PTS.fst.snd'
  have j : PTS M fun z : (Poset × ℕ) × ℕ => z.2 := PTS.snd
  exact PTS.cond' (pts_entry g i j) ((i.sub j).add (j.sub i)) (PTS.const 0)

theorem pts_spread : PTS M spread := by
  have xs : PTS M fun q : Poset => List.range q.code.N :=
    PTS.range' (pts_posetCode.comp pts_N)
  have h : PTS M fun z : Poset × ℕ => row z.1 z.2 :=
    pts_maxList (PTS.map₂ (F := fun z : Poset × ℕ => distance z.1 z.2)
      (pts_up xs) pts_distance)
  exact pts_maxList (PTS.map₂ (F := row) xs h)

theorem pts_colours : PTS M colours :=
  PTS.map₂ (F := fun (q : Poset) i => i % (spread q+1) + 1)
    (PTS.range' (pts_posetCode.comp pts_N))
    ((PTS.snd.mod (pts_up (pts_spread.add (PTS.const 1)))).add (PTS.const 1))

theorem pts_program : PTS M program :=
  (pts_graph.pair ((PTS.range' (pts_posetCode.comp pts_N)).pair pts_colours)).comp Sweep.pts_tape

theorem pts_script : PTS M script :=
  (pts_spread.add (PTS.const 2)).pair ((pts_posetCode.comp pts_N).pair pts_program)

theorem pts_discover : PTS M discover :=
  (PTS.ident.pair (Profiles.pts_quotient.comp pts_script)).comp Profiles.pts_inflate

end HasseJump.Clique.Search.Band
