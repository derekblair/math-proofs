import MathProofs.HasseJump.SignedActiveIndex
import MathProofs.HasseJump.CliqueSignedCost
import MathProofs.HasseJump.SignedKernelTime

/-! # Polynomial-time matrix translation and queries on the packet -/

namespace HasseJump.Clique.Active
open HasseTreedepth Param CountProgram
open Binary (Word)

variable {M : CostModel} {A : Type} [Code A] {N I J : A → ℕ} {Z : A → Word}
  {L : A → List ℕ}

theorem pts_readCell (n : PTS M N) (z : PTS M Z) (i : PTS M I) (j : PTS M J) :
    PTS M fun a => readCell (N a) (Z a) (I a) (J a) :=
  PTS.getD' z ((i.mul n).add j) false

theorem pts_shrink (n : PTS M N) (l : PTS M L) (z : PTS M Z) :
    PTS M fun a => shrink (N a) (L a) (Z a) :=
  PTS.map₂ (F := fun a (e : ℕ × ℕ) =>
    readCell (N a) (Z a) ((L a).getD e.1 0) ((L a).getD e.2 0))
    ((PTS.length' l).comp Binary.pts_decisions)
    (pts_readCell (pts_up n) (pts_up z) (PTS.getD' (pts_up l) PTS.snd.fst' 0)
      (PTS.getD' (pts_up l) PTS.snd.snd' 0))

private abbrev Cell := (List ℕ × Word) × ℕ × ℕ

theorem pts_restoreCell : PTS M fun x : Cell => restoreCell x.1.1 x.1.2 x.2 := by
  have l : PTS M fun x : Cell => x.1.1 := PTS.fst.fst'
  have z : PTS M fun x : Cell => x.1.2 := PTS.fst.snd'
  have a : PTS M fun q : Cell × ℕ × ℕ => decide (q.1.1.1.getD q.2.1 0 = q.1.2.1) :=
    PTS.eq' (PTS.getD' (pts_up l) PTS.snd.fst' 0) PTS.fst.snd'.fst'
  have b : PTS M fun q : Cell × ℕ × ℕ => decide (q.1.1.1.getD q.2.2 0 = q.1.2.2) :=
    PTS.eq' (PTS.getD' (pts_up l) PTS.snd.snd' 0) PTS.fst.snd'.snd'
  exact pts_anyB (F := fun q : Cell × ℕ × ℕ =>
    (decide (q.1.1.1.getD q.2.1 0 = q.1.2.1) && decide (q.1.1.1.getD q.2.2 0 = q.1.2.2)) &&
      readCell q.1.1.1.length q.1.1.2 q.2.1 q.2.2)
    ((PTS.length' l).comp Binary.pts_decisions) ((a.and' b).and'
      (pts_readCell (pts_up (PTS.length' l)) (pts_up z) PTS.snd.fst' PTS.snd.snd'))

theorem pts_expand (n : PTS M N) (l : PTS M L) (z : PTS M Z) :
    PTS M fun a => expand (N a) (L a) (Z a) :=
  PTS.map₂ (F := fun a => restoreCell (L a) (Z a)) (n.comp Binary.pts_decisions)
    (((pts_up (l.pair z)).pair PTS.snd).comp pts_restoreCell)

theorem pts_test : PTS M fun x : Packet × Word => test x.1 x.2 := by
  have n : PTS M fun x : Packet × Word => x.1.1.N := PTS.fst.fst'.comp pts_N
  have l : PTS M fun x : Packet × Word => x.1.2.1 := PTS.fst.snd'.fst'
  have small := pts_shrink n l PTS.snd
  have check := pts_eqB (pts_expand n l small) PTS.snd
  exact PTS.cond' check ((PTS.fst.snd'.snd'.pair small).comp Biclique.pts_rank)
    (PTS.const (false,[]))

theorem pts_recover : PTS M fun x : Packet × Word => recover x.1 x.2 := by
  have p : PTS M fun x : Packet × Word => x.1 := PTS.fst
  have r := (p.snd'.snd'.pair PTS.snd).comp Biclique.pts_seek
  have z := pts_expand (p.fst'.comp pts_N) p.snd'.fst' r.snd'.fst'
  have u := (p.fst'.pair z).comp Refinement.pts_finish
  exact PTS.cond' r.fst' ((PTS.const true).pair (z.pair u)) (PTS.const (false,[],[]))

theorem pts_answer : PTS M fun x : Packet × Biclique.Batch => answer x.1 x.2 :=
  ((PTS.fst.snd'.snd'.pair PTS.snd.fst').comp (PTS.map Biclique.pts_ask)).pair
    (((PTS.fst.pair PTS.snd.snd'.fst').comp (PTS.map pts_test)).pair
      ((PTS.fst.pair PTS.snd.snd'.snd').comp (PTS.map pts_recover)))

end HasseJump.Clique.Active
