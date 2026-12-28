import MathProofs.HasseJump.BagFold
import MathProofs.HasseJump.StackStep

/-! # Polynomial cost of a tape scan with bounded summaries

The height estimate applies before any shape or index test. Even on
a string consisting only of leaves the stack grows by one per record.
-/

namespace HasseJump.Frontier.BagTree
open HasseTreedepth Param Transfer.Traversal

variable {A : Type} (leaf : List ℕ → A) (node : List ℕ → A → A → A) (d : A)

private theorem advance_length (s : Stack A) (e : Bool × List ℕ) :
    (advance leaf node d s e).2.length ≤ s.2.length + 1 := by
  unfold advance
  cases s.1 <;> cases e.1 <;> cases decide (2 ≤ s.2.length) <;>
    simp only [Bool.cond_false,Bool.cond_true,List.length_cons,List.length_nil,
      List.length_tail] <;> omega

theorem reduceTape_length (w : Tape) :
    (reduceTape leaf node d w).2.length ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton w e ih =>
    rw [reduceTape,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append]
    exact (advance_length leaf node d (reduceTape leaf node d w) e).trans
      (Nat.succ_le_succ ih)

variable [Code A]

theorem reduceTape_size {k : ℕ} (small : ∀ a : A, csize a ≤ k) (w : Tape) :
    csize (reduceTape leaf node d w) ≤ w.length * k + w.length + 4 := by
  let s := reduceTape leaf node d w
  have len : s.2.length ≤ w.length := reduceTape_length leaf node d w
  have sum := (sum_map_le_of_mem (l := s.2) (v := csize) (B := k)
    (fun a _ => small a)).trans (Nat.mul_le_mul_right k len)
  have tag := csize_bool_le s.1
  change csize s.1 + csize s.2 + 1 ≤ _
  rw [csize_list]
  omega

section Programs
variable {M : CostModel} {I : Type} [Code I]
  {tipOp : I → List ℕ → A} {forkOp : I → List ℕ → A → A → A}

private theorem pts_advance
    (tipCost : PTS M fun q : I × List ℕ => tipOp q.1 q.2)
    (forkCost : PTS M fun q : I × List ℕ × A × A => forkOp q.1 q.2.1 q.2.2.1 q.2.2.2) :
    PTS M fun q : I × Stack A × Bool × List ℕ =>
      advance (tipOp q.1) (forkOp q.1) d q.2.1 q.2.2 := by
  have data : PTS M fun q : I × Stack A × Bool × List ℕ => q.2.1.2 := PTS.snd.fst'.snd'
  have row : PTS M fun q : I × Stack A × Bool × List ℕ => q.2.2.2 := PTS.snd.snd'.snd'
  have leafVal := (PTS.fst.pair row).comp tipCost
  have left := PTS.getD' data (PTS.const 1) d
  have right := PTS.getD' data (PTS.const 0) d
  have forkVal := (PTS.fst.pair (row.pair (left.pair right))).comp forkCost
  have tail := pts_tail (pts_tail data d) d
  have failed : PTS M fun _ : I × Stack A × Bool × List ℕ => ((false,[]) : Stack A) :=
    PTS.const _
  exact PTS.cond' PTS.snd.fst'.fst' (PTS.cond' PTS.snd.snd'.fst'
    ((PTS.const true).pair (PTS.cons' leafVal data))
    (PTS.cond' (PTS.le' (PTS.const 2) (PTS.length' data))
      ((PTS.const true).pair (PTS.cons' forkVal tail)) failed)) failed

theorem pts_reduceTape {k : ℕ} (small : ∀ a : A, csize a ≤ k)
    (tipCost : PTS M fun q : I × List ℕ => tipOp q.1 q.2)
    (forkCost : PTS M fun q : I × List ℕ × A × A => forkOp q.1 q.2.1 q.2.2.1 q.2.2.2) :
    PTS M fun q : I × Tape => reduceTape (tipOp q.1) (forkOp q.1) d q.2 := by
  have len : PolyIn (fun q : I × Tape => q.2.length) csize :=
    PolyIn.self.mono fun q => (length_le_csize q.2).trans (csize_snd_le q)
  refine pts_foldl_gen (pts_advance (tipOp := tipOp) (forkOp := forkOp) d tipCost forkCost)
    PTS.fst (PTS.const (true,[])) PTS.snd (((len.mul (PolyIn.const k)).add len).add (PolyIn.const 4)) ?_
  intro q i _
  have le : (q.2.take i).length ≤ q.2.length := by rw [List.length_take]; exact min_le_right _ _
  exact (reduceTape_size (tipOp q.1) (forkOp q.1) d small (q.2.take i)).trans
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right k le) le) 4)

theorem pts_singleRoot : PTS M (singleRoot (A := A)) :=
  PTS.fst.and' (PTS.eq' (PTS.length' PTS.snd) (PTS.const 1))

end Programs
end HasseJump.Frontier.BagTree
