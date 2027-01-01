import MathProofs.HasseJump.SlotBanks
import MathProofs.HasseJump.StackStep

/-! # Polynomial cost of annotating the output banks -/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open HasseTreedepth Param
open Frontier.Transfer.Traversal (pts_tail)

variable {M : CostModel}

theorem pts_mark : PTS M fun q : ℕ × Marking × OpCode => mark q.2.1 q.2.2 := by
  have s : PTS M fun q : ℕ × Marking × OpCode => q.2.1 := PTS.snd.fst'
  have o : PTS M fun q : ℕ × Marking × OpCode => q.2.2 := PTS.snd.snd'
  have b := PTS.getD' s.snd'.fst' (PTS.const 0) false
  have tail := pts_tail s.snd'.fst' false
  have forked := PTS.cons' (PTS.const true) (PTS.cons' (PTS.const false) tail)
  have rest := PTS.cond' (PTS.lt' o.fst' (PTS.const 2)) tail (PTS.cons' b tail)
  have bs := PTS.cond' (PTS.eq' o.fst' (PTS.const 2)) forked rest
  have inc := PTS.cond' (PTS.eq' o.fst' (PTS.const 1)) (PTS.const 1) (PTS.const 0)
  exact (s.fst'.add inc).pair (bs.pair (PTS.cons' (b.pair o) s.snd'.snd'))

private theorem mark_bound (s : Marking) (o : OpCode) :
    csize (mark s o) ≤ csize s + csize o + 11 := by
  let b := s.2.1.getD 0 false
  let t := s.2.1.tail
  have ht : csize t ≤ csize s.2.1 := by
    unfold t
    cases s.2.1 with
    | nil => exact le_rfl
    | cons a xs => change csize xs ≤ csize a + csize xs + 1; omega
  have hb : csize b ≤ 2 := csize_bool_le _
  have hw : csize (bif decide (o.1 = 2) then true :: false :: t else
      bif decide (o.1 < 2) then t else b :: t) ≤ csize s.2.1 + 6 := by
    have h0 := csize_bool_le false
    have h1 := csize_bool_le true
    cases decide (o.1 = 2) <;> cases decide (o.1 < 2) <;>
      simp only [Bool.cond_true,Bool.cond_false,csize_cons] <;> omega
  have inc : (bif decide (o.1 = 1) then 1 else 0 : ℕ) ≤ 1 := by
    cases decide (o.1 = 1) <;> decide
  change csize (mark s o) ≤ csize s.1 + (csize s.2.1 + csize s.2.2 + 1) + 1 + csize o + 11
  simp only [mark,csize_prod,csize_cons,csize_nat]
  dsimp only [b,t] at hw hb
  omega

theorem marking_size (xs : Tape) :
    csize (xs.foldl mark (0,[false],[])) ≤ 11*csize xs := by
  induction xs using List.reverseRecOn with
  | nil => decide
  | append_singleton xs o ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    apply (mark_bound _ _).trans
    have add := csize_append xs [o]
    rw [csize_cons,csize_nil] at add
    omega

theorem pts_annotate : PTS M annotate := by
  have rev : PTS M fun q : Tape => q.reverse := Frontier.pts_reverse PTS.ident
  have lim : PolyIn (fun q : Tape => 11*csize q) csize := (PolyIn.const 11).mul PolyIn.self
  have scan : PTS M fun q : Tape => q.reverse.foldl mark (0,[false],[]) := by
    refine pts_foldl_gen pts_mark (PTS.const 0) (PTS.const (0,[false],[])) rev lim ?_
    intro q i _
    refine (marking_size _).trans (Nat.mul_le_mul_left _ ?_)
    have h := csize_append (q.reverse.take i) (q.reverse.drop i)
    rw [List.take_append_drop] at h
    have eq : csize q.reverse = csize q := by simp [csize_list]
    have pos := one_le_csize (q.reverse.drop i)
    omega
  exact scan.fst'.pair scan.snd'.snd'

end HasseJump.Clique.Slots.Syntax.Compiler
