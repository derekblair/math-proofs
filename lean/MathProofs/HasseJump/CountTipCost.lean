import MathProofs.HasseJump.CountTip

/-! # Polynomial operations on the recorded tip and original sign matrix -/

namespace HasseJump.CountProgram.Targets
open Guarded HasseTreedepth Param Certificate
open Binary (Word)

variable {M : CostModel}

theorem pts_mark {A : Type} [Code A] {m : A → Mask} {l : A → Line}
    (mask : PTS M m) (line : PTS M l) : PTS M fun x => mark (m x) (l x) :=
  PTS.map₂ (F := fun x e => (m x,e)) line ((pts_up mask).pair PTS.snd)

private theorem pts_probes : PTS M fun q : ℕ × Word => probes q.1 q.2 := by
  have es : PTS M fun q : ℕ × Word => Binary.decisions q.1 := PTS.fst.comp Binary.pts_decisions
  exact PTS.map₂ (PTS.range' (PTS.length' PTS.snd))
    ((PTS.getD' (pts_up es) PTS.snd (0,0)).pair (PTS.getD' PTS.fst.snd' PTS.snd false))

private theorem pts_nonneg : PTS M fun q : Weights × (ℕ × ℕ) => nonneg q.1 q.2 := by
  have bit : PTS M fun q : Weights × (ℕ × ℕ) => entry q.1.1 q.2.1 q.2.2 :=
    pts_entry PTS.fst.fst' PTS.snd.fst' PTS.snd.snd'
  have mag : PTS M fun q : Weights × (ℕ × ℕ) => Binary.weight q.1.2 q.2 :=
    PTS.getD' (PTS.getD' PTS.fst.snd' PTS.snd.fst' []) PTS.snd.snd' []
  exact bit.not'.or' ((mag.pair (PTS.const [])).comp pts_numericEq)

private abbrev Probe := (ℕ × ℕ) × Bool
private abbrev Inquiry := Weights × List ℕ × List ℕ × Probe

private theorem pts_inspect :
    PTS M fun q : Inquiry => inspect q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have x : PTS M fun q : Inquiry => q.2.2.2 := PTS.snd.snd'.snd'
  have b : PTS M fun q : Inquiry => q.2.1 := PTS.snd.fst'
  have g : PTS M fun q : Inquiry => q.2.2.1 := PTS.snd.snd'.fst'
  have t := x.snd'.and' (PTS.eq' (PTS.getD' g (pts_idx b x.fst'.fst') 0)
    (PTS.getD' g (pts_idx b x.fst'.snd') 0))
  exact (t.not'.pair (x.snd'.not'.or' t)).pair
    (t.not'.or' ((PTS.fst.pair x.fst').comp pts_nonneg))

abbrev LeafInput := ℕ × Weights × Word × List ℕ × Key

theorem pts_leafLine :
    PTS M fun q : LeafInput => leafLine q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have bits : PTS M fun q : LeafInput => probes q.1 q.2.2.1 :=
    (PTS.fst.pair PTS.snd.snd'.fst').comp pts_probes
  have b : PTS M fun q : LeafInput => q.2.2.2.1 := PTS.snd.snd'.snd'.fst'
  have g : PTS M fun q : LeafInput => q.2.2.2.2.1.g := pts_g PTS.snd.snd'.snd'.snd'.fst'
  have l : PTS M fun q : LeafInput =>
      (probes q.1 q.2.2.1).map (inspect q.2.1 q.2.2.2.1 q.2.2.2.2.1.g) :=
    PTS.map₂ bits ((PTS.fst.snd'.fst'.pair
      ((pts_up b).pair ((pts_up g).pair PTS.snd))).comp pts_inspect)
  have k := (g.comp pts_classCount).add
    (PTS.length' (PTS.filter₂ (P := fun _ (u : Check) => !u.1.1) l PTS.snd.fst'.fst'.not'))
  have m := PTS.map₂ (F := fun _ (u : Check) => u.1) l PTS.snd.fst'
  have ok : PTS M fun q : LeafInput => ((probes q.1 q.2.2.1).map
      (inspect q.2.1 q.2.2.2.1 q.2.2.2.2.1.g)).all Prod.snd :=
    pts_allB (F := fun q : LeafInput × Check => q.2.2) l PTS.snd.snd'
  exact PTS.cond' ok (pts_mark m (((PTS.const (1,0)).pair
    ((PTS.const (1,0)).pair k)).comp pts_productTerm)) (PTS.const [])

end HasseJump.CountProgram.Targets
