import MathProofs.HasseJump.ThinInputCost
import MathProofs.HasseJump.ThinWord
import MathProofs.HasseJump.PatternCost

/-! # Charging the arithmetic test and the entire word decoder -/

namespace HasseJump.Thin.Grid
open HasseTreedepth Param SixCycle

variable {M : CostModel}

theorem pts_testValue : PTS M fun z : Grid × ℕ => z.1.testValue z.2 := by
  have g : PTS M fun z : Grid × ℕ => z.1.raw := pts_up Grid.pts_raw
  have r : PTS M fun z : Grid × ℕ => z.1.build.raw :=
    pts_up (pts_build.comp SixCycle.pts_raw)
  have len : PTS M fun z : Grid × ℕ => z.1.build.edges.length :=
    (PTS.length' r.snd').of_eq fun z => by rw [Instance.raw,List.length_map]
  have h := (((PTS.const 2).mul g.fst').add (PTS.const 1)).add ((PTS.const 2).mul g.snd'.fst')
  exact PTS.eq' ((PTS.snd.add (PTS.const 1)).add h)
    (((PTS.const 2).mul r.fst').add ((PTS.const 2).mul len))

private theorem pts_candidates {A : Type} [Code A] {G : A → RawGrid}
    {D : A → List ℕ} {R : A → ℕ} (g : PTS M G) (d : PTS M D) (r : PTS M R) :
    PTS M fun a => candidates (G a) (D a) (R a) := by
  have q : PTS M fun z : A × ℕ => (G z.1).1 := pts_up g.fst'
  have i : PTS M fun z : A × ℕ => pairStart (G z.1).1 z.2 (R z.1) :=
    (((PTS.const 2).mul q).add (PTS.const 1)).add
      ((PTS.const 2).mul ((PTS.snd.mul q).add (pts_up r)))
  exact PTS.filter₂ (P := fun a c =>
    !decide (pairStart (G a).1 c (R a) ∈ (D a).toFinset) &&
    !decide (pairStart (G a).1 c (R a)+1 ∈ (D a).toFinset))
    (PTS.range' g.snd'.fst')
    ((Frontier.pts_inList (pts_up d) i).not'.and'
      (Frontier.pts_inList (pts_up d) (i.add (PTS.const 1))).not')

theorem pts_letters : PTS M fun z : RawGrid × List ℕ => letters z.1 z.2 := by
  have g : PTS M fun z : (RawGrid × List ℕ) × ℕ => z.1.1 := PTS.fst.fst'
  have r : PTS M fun z : (RawGrid × List ℕ) × ℕ => z.2 := PTS.snd
  have cs := pts_candidates g PTS.fst.snd' r
  have m := g.snd'.fst'
  have c : PTS M fun z : (RawGrid × List ℕ) × ℕ =>
      (candidates z.1.1 z.1.2 z.2).getD 0 z.1.1.2.1 := by
    refine (PTS.cond' (PTS.lt' (PTS.const 0) (PTS.length' cs))
      (PTS.getD' cs (PTS.const 0) 0) m).of_eq fun z => ?_
    cases candidates z.1.1 z.1.2 z.2 <;> simp
  have j := PTS.getD' (PTS.getD' g.snd'.snd' c []) r 0
  exact PTS.map₂ (F := fun z : RawGrid × List ℕ => chooseAt z.1 z.2)
    (PTS.range' PTS.fst.fst') (PTS.cond' (PTS.lt' c m)
      (PTS.cond' (PTS.eq' j (PTS.const 0)) r (j.sub (PTS.const 1))) r)

theorem pts_checkWord : PTS M fun z : RawGrid × List ℕ => checkWord z.1 z.2 := by
  have cs : PTS M fun z : RawGrid × List ℕ => List.range z.1.2.1 :=
    PTS.range' PTS.fst.snd'.fst'
  have rs : PTS M fun z : (RawGrid × List ℕ) × ℕ => List.range z.1.1.1 :=
    PTS.range' PTS.fst.fst'.fst'
  have row : PTS M fun z : (RawGrid × List ℕ) × ℕ => z.1.1.2.2.getD z.2 [] :=
    PTS.getD' PTS.fst.fst'.snd'.snd' PTS.snd []
  have val : PTS M fun z : ((RawGrid × List ℕ) × ℕ) × ℕ => z.1.1.2.getD z.2 0 :=
    PTS.getD' PTS.fst.fst'.snd' PTS.snd 0
  exact pts_allB cs (pts_anyB rs
    (PTS.eq' (PTS.getD' (pts_up row) PTS.snd 0) (val.add (PTS.const 1))))

theorem pts_word : PTS M fun z : Grid × List ℕ => z.1.word z.2 := by
  have d : PTS M fun z : Grid × List ℕ => deletions z.1.build.n z.2 :=
    ((pts_up (pts_build.comp SixCycle.pts_raw)).pair PTS.snd).comp pts_deletions
  exact ((pts_up Grid.pts_raw).pair d).comp pts_letters

theorem pts_testOrder : PTS M fun z : Grid × List ℕ => z.1.testOrder z.2 :=
  ((pts_up Grid.pts_raw).pair pts_word).comp pts_checkWord

end HasseJump.Thin.Grid
