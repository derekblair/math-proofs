import MathProofs.HasseJump.AnnotationAgreement
import MathProofs.HasseJump.AnnotationPushCost
import MathProofs.HasseJump.AnnotationGenerate

/-! # Charging the prefix counter with the directory as data -/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader
open HasseTreedepth Param
open Slots.Syntax (Tape)
open Binary (Word)

variable {M : CostModel}

theorem pts_pile : PTS M fun q : Context × Tape => q.2.foldl (push q.1) (0,[]) := by
  have e : PTS M fun q : Context × Tape => q.1 := PTS.fst
  have g := (e.comp pts_keys).2
  have d : PolyIn (fun q : Context × Tape => q.1.2.2.2.2.1) csize :=
    e.snd'.snd'.snd'.snd'.fst'.2.mono fun _ => Nat.le_succ _
  have m : PolyIn (fun q : Context × Tape => square q.1.2.2.1) csize :=
    (pts_square e.snd'.snd'.fst').2.mono fun _ => Nat.le_succ _
  have cell := (g.add ((PolyIn.const 3).mul d)).add (PolyIn.const 2)
  have frame := ((g.mul cell).add g).add (PolyIn.const 1)
  have inc : PolyIn (fun q : Context × Tape => increase q.1) csize :=
    (frame.add ((PolyIn.const 2).mul m)).add (PolyIn.const 3)
  have len : PolyIn (fun q : Context × Tape => q.2.length) csize :=
    PolyIn.self.mono fun q => (length_le_csize _).trans (csize_snd_le q)
  refine pts_foldl_gen pts_push PTS.fst (PTS.const (0,[])) PTS.snd
    ((PolyIn.const 3).add (len.mul inc)) ?_
  intro q i _
  apply (pile_size q.1 (q.2.take i)).trans
  rw [List.length_take]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_right _ _)) _

theorem pts_ask : PTS M fun x : Arg × ℕ × Word => ask x.1 x.2.1 x.2.2 := by
  have x : PTS M fun x : Arg × ℕ × Word => x := PTS.ident
  have b := x.fst'.fst'
  have q := x.fst'.snd'.snd'
  have w := x.snd'.snd'
  have m := PTS.length' (q.comp Routes.pts_generate).fst'
  have d := m.add (PTS.const 1)
  have e := b.pair (x.fst'.snd'.fst'.pair
    (q.fst'.snd'.pair (q.fst'.fst'.pair (d.pair w))))
  have s := (e.pair q.snd').comp pts_pile
  have ok := PTS.le' (PTS.length' w) m
  refine pts_collect (test := fun (z : Arg × ℕ × Word) (u : Key) =>
    decide (z.2.2.length ≤ (Routes.generate z.1.2.2).1.length) &&
      z.1.1.1.2.2.getD u.1 false && decide (u.2 = z.2.1))
    d (PTS.getD' s.snd' (PTS.const 0) []) ?_
  exact ((pts_up ok).and' (PTS.getD' (pts_up b.fst'.snd'.snd') PTS.snd.fst' false)).and'
    (PTS.eq' PTS.snd.snd' (pts_up x.snd'.fst'))

end HasseJump.Clique.Verifier.Sparse.Dense.Reader
