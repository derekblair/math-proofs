import HasseAffineLength

/-! Bound a jump by original instructions. The proposed row count
is only a hint. Check the shorter family again on the live stacks. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L : Type} [DecidableEq K]

/-- The budget is n+1. Proof fields are erased during execution. -/
structure Stride (P : Program K L) (l : L) (v : File K) (n : ℕ) where
  result : Jump K L
  path : Follows P (some l) (memory v 0) result.1 (memory result.2.1 0) result.2.2.expand
  positive : 0 < result.2.2.ticks
  fits : result.2.2.ticks ≤ n+1

variable {P : Program K L} {l : L} {v : File K}

private def acceptJump (n : ℕ) (r : Jump K L)
    (path : Follows P (some l) (memory v 0) r.1 (memory r.2.1 0) r.2.2.expand) :
    Option (Stride P l v n) :=
  if h : 0 < r.2.2.ticks ∧ r.2.2.ticks ≤ n+1 then
    some ⟨r,path,h.1,h.2⟩
  else none

private def unitStride (Q : Program K L) (i : L) (w : File K) (k : ℕ) : Stride Q i w k := by
  have len : (single Q i w).2.2.ticks = 1 := by rw [← Tile.length] <;> rfl
  refine ⟨single Q i w,single_ok Q i w,?_,?_⟩
  · rw [len]
    exact Nat.zero_lt_one
  · rw [len]
    exact Nat.succ_le_succ (Nat.zero_le _)

/-- A cut inside a run of one label. Require the same return and
disjoint stack checks as for the entire band. -/
private def horizontal (P : Program K L) (eq : MatchPC L) (l : L) (v : File K)
    (n : ℕ) : Stride P l v n :=
  match h : many P eq 0 l v ⟨(n : ℤ)+1,0⟩ with
  | some r =>
    let tile : Tile := ⟨[r.2.2],1⟩
    have path : Follows P (some l) (memory v 0) r.1 (memory r.2.1 0) tile.expand := by
      change Follows P _ _ _ _ (([0] : List ℕ).flatMap fun i => expand i [r.2.2])
      simpa only [expand,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
        many_ok h 0 le_rfl
    match acceptJump n (r.1,r.2.1,tile) path with
    | some a => a
    | none => unitStride P l v n
  | none => unitStride P l v n

private def shorter (P : Program K L) (eq : MatchPC L) (depth : ℕ) (l : L)
    (v : File K) (n cap : ℕ) : Option (Stride P l v n) :=
  if cap < 3 then none else
    match h : trial P eq depth l v cap with
    | none => none
    | some r => acceptJump n (some l,r.1,r.2) (trial_ok h)

/-- For a constant row length the quotient proposes exactly the
number of whole rows that fit. A variable length can give a poor
guess. Neither progress nor correctness depends on that guess. -/
def stride (P : Program K L) (eq : MatchPC L) (depth : ℕ) (l : L)
    (v : File K) (n : ℕ) : Stride P l v n :=
  let r := advance P eq depth l v
  match acceptJump n r (advance_ok P eq depth l v).1 with
  | some a => a
  | none =>
    let cap := (n+1) / (r.2.2.ticks / r.2.2.count)
    match shorter P eq depth l v n cap with
    | some a => a
    | none => horizontal P eq l v n

theorem Stride.decreases {n : ℕ} (a : Stride P l v n) : n+1-a.result.2.2.ticks < n+1 :=
  Nat.sub_lt (Nat.succ_pos n) a.positive

private theorem accepted_file {n : ℕ} {r : Jump K L}
    {path : Follows P (some l) (memory v 0) r.1 (memory r.2.1 0) r.2.2.expand}
    {a : Stride P l v n} (h : acceptJump n r path = some a) :
    a.result.2.1 = r.2.1 := by
  unfold acceptJump at h
  split at h
  · cases h; rfl
  · contradiction

/-- Lift a property of the four possible output files through the budget
test. In particular a horizontal cut always uses a constant span. -/
theorem stride_cases (P : Program K L) (eq : MatchPC L) (depth : ℕ) (l : L)
    (v : File K) (n : ℕ) (good : File K → Prop)
    (full : good (advance P eq depth l v).2.1)
    (rows : ∀ cap r, trial P eq depth l v cap = some r → good r.1)
    (part : ∀ r, many P eq 0 l v ⟨(n : ℤ)+1,0⟩ = some r → good r.2.1)
    (one : good (single P l v).2.1) :
    good (stride P eq depth l v n).result.2.1 := by
  have short {cap : ℕ} {a : Stride P l v n}
      (ok : shorter P eq depth l v n cap = some a) : good a.result.2.1 := by
    unfold shorter at ok
    split at ok
    · contradiction
    · split at ok
      · contradiction
      · rename_i r hit
        rw [accepted_file ok]
        exact rows cap r hit
  have across : good (horizontal P eq l v n).result.2.1 := by
    dsimp only [horizontal]
    split
    · rename_i r hit
      split
      · rename_i a ok
        rw [accepted_file ok]
        exact part r hit
      · exact one
    · exact one
  dsimp only [stride]
  split
  · rename_i a ok
    rw [accepted_file ok]
    exact full
  · split
    · rename_i a ok
      exact short ok
    · exact across

end HasseCounting.Stack.Replay.Batch
