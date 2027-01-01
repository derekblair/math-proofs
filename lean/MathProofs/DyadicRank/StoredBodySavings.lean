import MathProofs.DyadicRank.StoredBodyRuns

/-! Each equality with the next key eliminates one complete row
product. A new endpoint multiplication and addition are still needed. -/
namespace DyadicRank.StoredBody.Runs
open StoredWalk
variable {n : Nat}

def discount (p : Nat) (t : Pair n) : List (Group n) → Nat
  | [] => 0
  | b :: _ => if t.2.2 = b.mids then p*(b.mids.length+1) else 0

def savings (p : Nat) : List (Pair n) → Nat
  | [] => 0
  | t :: ts => discount p t (group ts) + savings p ts

theorem block_count (p : Nat) (a : Fin n) (b : Group n) :
    gates (block p a b) = p*(b.mids.length+1) + gates b.coeff := by
  have aux (is : List (Fin p)) :
      gates (chain true (factor a b.mids) b.coeff is) =
        is.length*(b.mids.length+1) + gates b.coeff := by
    induction is with
    | nil => simp [chain]
    | cons i is ih =>
      rw [chain,gates,factor_count,ih,List.length_cons,Nat.succ_mul]
      omega
  simpa only [block,List.length_finRange] using aux (List.finRange p)

theorem push_count (p : Nat) (a : Fin n) (t : Pair n) (bs : List (Group n)) :
    gates (assemble p a (push t bs)) + discount p t bs =
      gates (piece p a t) + gates (assemble p a bs) + 1 := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    rw [push,discount]
    by_cases h : t.2.2 = b.mids
    · rw [ite_eq_left h,ite_eq_left h]
      simp only [assemble,chain,gates,block_count,piece_count,h,endpoints]
      rw [Nat.mul_succ]
      omega
    · rw [ite_eq_right h,ite_eq_right h]
      rfl

theorem count_eq (p : Nat) (N : Graph n) (a : Fin n) :
    (emitBody p N a).1.length + savings p (work N) = size p N := by
  rw [emitBody,emit_count,List.length_nil,Nat.zero_add,expr,← formula_count p N a,formula]
  induction work N with
  | nil => rfl
  | cons t ts ih =>
    rw [group,savings,← Nat.add_assoc,push_count,chain,gates]
    omega

theorem count_le (p : Nat) (N : Graph n) (a : Fin n) :
    (emitBody p N a).1.length ≤ size p N :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (count_eq p N a))

end DyadicRank.StoredBody.Runs
