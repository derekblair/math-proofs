import MathProofs.HasseJump.ExpressionPoolCode
import MathProofs.HasseJump.PatternCost

/-! # Stable selection on a list of candidate tapes

Scan from the right, replacing the current tape on a tie. The empty
list represents failure, distinct from a singleton with an empty tape.
-/

namespace HasseJump.Clique.Search.Coded
open HasseTreedepth Param Slots.Syntax

private def prefer (x : Tape) (b : List Tape) : List Tape :=
  bif decide (b.length = 0) || decide (x.length ≤ (b.getD 0 []).length) then [x] else b

def pick (b : List Tape) : List Tape := b.foldr prefer []

theorem pick_eq {n k : ℕ} (b : Bank (Fin n) (Fin k)) :
    pick (b.map named) = ((best b).map named).toList := by
  have len (t : Term (Fin n) (Fin k)) : (named t).length = t.nodes :=
    encode_length Fin.val Fin.val t
  induction b with
  | nil => rfl
  | cons t b ih =>
    rw [List.map_cons,pick,List.foldr_cons,← pick,ih,best]
    cases best b with
    | none => rfl
    | some u =>
      change (bif decide ((named t).length ≤ (named u).length) then [named t] else [named u]) =
        ((if t.nodes ≤ u.nodes then some t else some u).map named).toList
      rw [len,len]
      by_cases le : t.nodes ≤ u.nodes
      · rw [decide_eq_true le,Bool.cond_true,if_pos le] <;> rfl
      · rw [decide_eq_false le,Bool.cond_false,if_neg le] <;> rfl

private theorem fold_size (s : List Tape) (d : ℕ) (m : ∀ x ∈ s, csize x ≤ d)
    (b : List Tape) (h : csize b ≤ d+2) :
    csize (s.foldl (fun a x => prefer x a) b) ≤ d+2 := by
  induction s generalizing b with
  | nil => exact h
  | cons x s ih =>
    rw [List.foldl_cons]
    refine ih (fun y hy => m y (List.mem_cons_of_mem _ hy)) _ ?_
    have bound := m x List.mem_cons_self
    unfold prefer
    cases (decide (b.length = 0) || decide (x.length ≤ (b.getD 0 []).length)) with
    | false => exact h
    | true => exact Nat.succ_le_succ (Nat.succ_le_succ bound)

theorem pts_pick {M : CostModel} : PTS M pick := by
  have op : PTS M fun q : Unit × List Tape × Tape => prefer q.2.2 q.2.1 := by
    have b : PTS M fun q : Unit × List Tape × Tape => q.2.1 := PTS.snd.fst'
    have x : PTS M fun q : Unit × List Tape × Tape => q.2.2 := PTS.snd.snd'
    have blank := PTS.eq' (PTS.length' b) (PTS.const 0)
    have short := PTS.le' (PTS.length' x) (PTS.length' (PTS.getD' b (PTS.const 0) []))
    exact PTS.cond' (blank.or' short) (PTS.cons' x (PTS.const [])) b
  have rev : PTS M fun b : List Tape => b.reverse := Frontier.pts_reverse PTS.ident
  have size : PolyIn (fun b : List Tape => csize b+2) csize := PolyIn.self.add (PolyIn.const 2)
  refine (pts_foldl_gen op (PTS.const ()) (PTS.const []) rev size ?_).of_eq fun b => ?_
  · intro b i _
    refine fold_size _ (csize b) ?_ [] (by rw [csize_nil]; omega)
    intro x hx
    exact csize_le_of_mem (List.mem_reverse.mp (List.mem_of_mem_take hx))
  · rw [pick,List.foldr_eq_foldl_reverse] <;> rfl

end HasseJump.Clique.Search.Coded
