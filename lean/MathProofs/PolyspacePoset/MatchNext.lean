import MathProofs.PolyspacePoset.MatchHistory

/-! Reading a history and taking the first linked survivor
recovers the next record of the specified greedy partition. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume

variable {α : Type} [DecidableEq α] {link : α → α → Bool} {r : ℕ → ℕ → Bool}

theorem next_record (e : Keying α) (ok : ∀ x y, r (e.code x) (e.code y) = link x y)
    (k : ℕ) (xs : List α) (d : xs.Nodup) (h : xs.length ≤ k) (i : ℕ) :
    let l := (group link k xs).map e.up.code
    nextKey r (remainderKeys e xs (past l i)) = nth l i := by
  induction k generalizing xs i with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    simp [nextKey,remainderKeys,group,nth]
  | succ k ih =>
    cases xs with
    | nil => simp [nextKey,remainderKeys,group,nth]
    | cons x xs =>
      obtain ⟨hx,nd⟩ := List.nodup_cons.mp d
      have sz : xs.length ≤ k := Nat.le_of_succ_le_succ h
      cases i with
      | zero =>
        have a : remainderKeys e (x::xs) [] = e.code x::xs.map e.code := by
          simp [remainderKeys,available,hasLabel]
        dsimp only
        change nextKey r (remainderKeys e (x::xs) []) = _
        rw [a,nextKey,ite_eq_left (by simp)]
        change joint (e.code x) (nth ((xs.map e.code).filter (r (e.code x))) 0) = _
        rw [first_key e ok,group]
        cases xs.find? (link x) <;> rfl
      | succ i =>
        dsimp only
        rw [group]
        cases a : xs.find? (link x) with
        | none =>
          simp only [List.map_cons,past_cons]
          rw [past_rotate,show e.up.code (.single x) = joint (e.code x) 0 from rfl,
            rest_single e x xs hx]
          exact ih xs nd sz i
        | some y =>
          simp only [List.map_cons,past_cons]
          rw [past_rotate,show e.up.code (.pair x y) = joint (e.code x) (e.code y) from rfl,
            rest_pair e x y xs hx nd]
          exact ih _ (nd.erase y) (List.length_erase_le.trans sz) i

theorem next_partition (e : Keying α) (ok : ∀ x y, r (e.code x) (e.code y) = link x y)
    (xs : List α) (d : xs.Nodup) (i : ℕ) :
    let l := (partition link xs).map e.up.code
    nextKey r (remainderKeys e xs (past l i)) = nth l i :=
  next_record e ok xs.length xs d le_rfl i

end PolyspacePoset.Store.Physical.Builder
