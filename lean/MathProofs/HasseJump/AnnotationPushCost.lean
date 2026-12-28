import MathProofs.HasseJump.AnnotationBookCost

/-! # One step and all intermediate stack sizes on untrusted numerical inputs -/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader
open HasseTreedepth Param
open Slots.Syntax (OpCode Tape)
open Frontier.Transfer (listBudget)
open Frontier.Transfer.Traversal (pts_tail)

abbrev Task := Context × Pile × OpCode

variable {M : CostModel}

theorem pts_propose : PTS M fun q : Task => propose q.1 q.2.1 q.2.2 := by
  have q : PTS M fun q : Task => q := PTS.ident
  have e := q.fst'
  have b := e.fst'
  have a := q.snd'.snd'
  have o := q.snd'.fst'.fst'
  have fs := q.snd'.fst'.snd'
  have w := e.snd'.snd'.snd'.snd'.snd'
  have i := PTS.getD' (PTS.range' e.snd'.fst') a.snd'.fst' 0
  have j := PTS.getD' (PTS.range' e.snd'.fst') a.snd'.snd' 0
  have r := PTS.getD' fs (PTS.const 0) []
  have u := PTS.getD' fs (PTS.const 1) []
  have tag (m : ℕ) := PTS.eq' a.fst' (PTS.const m)
  have joined := pts_mergeSheets b e.snd'.snd'.fst' w o e.snd'.snd'.snd'.snd'.fst' u r
  have change1 := pts_rewrite b.snd'.snd'.fst'.fst' i j r
  have change2 := pts_rewrite b.snd'.snd'.fst'.snd' i j r
  dsimp only [propose]
  refine PTS.cond' (tag 0) ?_ (PTS.cond' (tag 1) (pts_flags b i w o)
    (PTS.cond' (tag 2) joined (PTS.cond' (tag 3) change1 change2)))
  exact pts_literals (bits := fun _ (_ : Unit) => [])
    (key := fun x : Task => fun _ => (x.1.1.1.2.1,0)) w o
    (PTS.const []) ((pts_up b.fst'.snd'.fst').pair (PTS.const 0))

theorem pts_keys : PTS M keys :=
  PTS.product' PTS.fst.fst'.fst'.fst' (PTS.range' (PTS.snd.snd'.snd'.fst'.add (PTS.const 1)))

theorem pts_push : PTS M fun q : Task => push q.1 q.2.1 q.2.2 := by
  have q : PTS M fun q : Task => q := PTS.ident
  have tag := q.snd'.snd'.fst'
  have m := pts_square q.fst'.snd'.snd'.fst'
  have s := q.snd'.fst'
  have step := PTS.cond' (PTS.eq' tag (PTS.const 1)) (PTS.const 2)
    (PTS.cond' (PTS.eq' tag (PTS.const 2)) (m.add m) (PTS.const 0))
  have tail := pts_tail s.snd' []
  have rest := PTS.cond' (PTS.le' tag (PTS.const 1)) s.snd'
    (PTS.cond' (PTS.eq' tag (PTS.const 2)) (pts_tail tail []) tail)
  have eq : Lookup M ℕ := PTS.eq' PTS.fst PTS.snd
  have frame := pts_pack q.fst'.snd'.snd'.snd'.snd'.fst' (q.fst'.comp pts_keys)
    pts_propose (eq.prod eq)
  exact (s.fst'.add step).pair (PTS.cons' frame rest)

private theorem keep_size (fs : List Sheet) (a : ℕ) : csize (keep fs a) ≤ csize fs := by
  have tail (zs : List Sheet) : csize zs.tail ≤ csize zs := by
    cases zs with
    | nil => exact le_rfl
    | cons x xs => rw [List.tail_cons,csize_cons]; omega
  unfold keep
  cases decide (a ≤ 1) <;> cases decide (a = 2) <;>
    first | exact le_rfl | exact tail fs | exact (tail fs.tail).trans (tail fs)

noncomputable def increase (e : Context) :=
  let g := csize (keys e)
  listBudget g (g + 3*e.2.2.2.2.1 + 2) + 2*square e.2.2.1 + 3

theorem push_size (e : Context) (s : Pile) (a : OpCode) :
    csize (push e s a) ≤ csize s + increase e := by
  have le : delta (square e.2.2.1) a.1 ≤ 2*square e.2.2.1 + 2 := by
    unfold delta
    cases decide (a.1 = 1) <;> cases decide (a.1 = 2) <;>
      simp only [Bool.cond_true,Bool.cond_false] <;> omega
  have kept := keep_size s.2 a.1
  have frame := pack_size e.2.2.2.2.1 (keys e) (propose e s a)
  have sz : csize s = s.1+1 + csize s.2 + 1 := rfl
  rw [push,csize_prod,csize_nat,csize_cons]
  dsimp only [increase]
  omega

theorem pile_size (e : Context) (xs : Tape) :
    csize (xs.foldl (push e) (0,[])) ≤ 3 + xs.length * increase e := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,Nat.succ_mul,← Nat.add_assoc]
    exact (push_size e _ a).trans (Nat.add_le_add_right ih _)

end HasseJump.Clique.Verifier.Sparse.Dense.Reader
