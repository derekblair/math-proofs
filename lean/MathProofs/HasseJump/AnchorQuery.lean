import MathProofs.HasseJump.AnchorStars
import MathProofs.HasseJump.StarPath
import MathProofs.HasseJump.PairFeedback

/-! # From windows and leaf owners to a single minimum-jump counting query -/

namespace HasseJump.AnchorOrder
open HasseTreedepth Param Finset Relation

variable {M : CostModel}

theorem pts_size : PTS M size :=
  (PTS.fst.add (PTS.length' PTS.snd.fst')).add (PTS.length' PTS.snd.snd')

theorem pts_arc : PTS M fun a : Data × ℕ × ℕ => arc a.1 a.2.1 a.2.2 := by
  have q : PTS M fun a : Data × ℕ × ℕ => a.1 := PTS.fst
  have i : PTS M fun a : Data × ℕ × ℕ => a.2.1 := PTS.snd.fst'
  have j : PTS M fun a : Data × ℕ × ℕ => a.2.2 := PTS.snd.snd'
  have b := q.fst'.add (PTS.length' q.snd'.fst')
  have u := PTS.getD' q.snd'.fst' (i.sub q.fst') (0,0)
  have v := PTS.getD' q.snd'.fst' (j.sub q.fst') (0,0)
  have a := PTS.getD' q.snd'.snd' (i.sub b) 0
  exact PTS.cond' (PTS.lt' i q.fst')
    (PTS.cond' (PTS.lt' j q.fst') (PTS.eq' (i.add (PTS.const 1)) j)
      ((PTS.lt' j b).and' (PTS.eq' v.fst' i)))
    (PTS.cond' (PTS.lt' i b)
      (((PTS.lt' j q.fst').and' (PTS.lt' u.fst' j)).and' (PTS.eq' u.snd' j))
      ((PTS.lt' j b).and' (PTS.eq' a j)))

theorem pts_code : PTS M code :=
  StrictPath.pts_matrix (R := arc) pts_arc pts_size

theorem pts_source : PTS M source :=
  ((pts_code (M := M)).pair (PTS.range' PTS.fst)).recode fun _ => rfl

noncomputable def query (q : Data) := Modulator.query (source q)

theorem pts_query : PTS M query :=
  (pts_source (M := M)).comp Modulator.pts_query

variable (q : Data)

theorem query_count :
    Modulator.countTarget (query q) = extCount (TransGen (edge q)) univ :=
  (Modulator.query_count (source q)).trans
    (PosetCode.count_eq_of_equiv (P := code q) (lt := TransGen (edge q))
      (Equiv.refl _) (reach q))

theorem query_spec :
    let y := (query q).val
    let Q := y.1.code
    let G := HasseAdj Q.rel
    let B := deletionSet Q.N y.2.1
    Q.N = 2*size q ∧ Q.height ≤ 2 ∧
    y.2.1.length = 2*q.1 ∧ Modulator.ValidList Q.N y.2.1 ∧ ForestAfter G B ∧ FourAfter G B ∧
    y.2.2 = size q - 1 ∧ jumpNumber y.1 = y.2.2 ∧ KnownPairs Q ∧
    feedbackNumber G ≤ 2*q.1 ∧ Q.td ≤ 2*q.1+4 ∧ treewidth G ≤ 2*q.1+3 ∧ pathwidth G ≤ 2*q.1+3 := by
  obtain ⟨height,validity,forest,_,jumps,pairs⟩ := (query q).property
  have len : (query q).val.2.1.length = 2*q.1 := by
    change (doubleList (List.range q.1)).length = _
    rw [Modulator.length_double,List.length_range]
  have widths := StarDeletion.lifted_widths (code q) (order q).isPoset (stars q)
  have depth := congrArg (fun k : ℕ => 2*k+4) (anchors_card q)
  have width := congrArg (fun k : ℕ => 2*k+3) (anchors_card q)
  exact ⟨rfl,height,len,validity,forest,coded_four (code q) (List.range q.1) (uniform q),
    rfl,jumps,pairs,(feedback_le forest).trans_eq (validity.2.symm.trans len),
    widths.1.trans_eq depth,widths.2.1.trans_eq width,widths.2.2.trans_eq width⟩

end HasseJump.AnchorOrder
