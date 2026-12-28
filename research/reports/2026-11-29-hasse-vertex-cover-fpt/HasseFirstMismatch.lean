import HasseTandem

/-! Compare a predicted action word at each absolute position. On
failure the counter freezes at the first disagreement. Neither the
machine nor its transition count is controlled by the predictions. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem

def compareOne (want : ℕ → ℕ) (a : ℕ × Bool) (z : ℕ) : ℕ × Bool :=
  if a.2 && want a.1 == z then (a.1+1,true) else (a.1,false)

def Agrees (want : ℕ → ℕ) (start : ℕ) (xs : List ℕ) (n : ℕ) : Prop :=
  ∀ j < n, xs[j]? = some (want (start+j))

private theorem agrees_cons (want : ℕ → ℕ) (start z : ℕ) (xs : List ℕ) (n : ℕ)
    (head : want start = z) (tail : Agrees want (start+1) xs n) :
    Agrees want start (z :: xs) (n+1) := by
  intro j lt
  cases j with
  | zero => exact congrArg some head.symm
  | succ j =>
    rw [List.getElem?_cons_succ,show start+j.succ = start+1+j by omega]
    exact tail j (Nat.lt_of_succ_lt_succ lt)

private theorem frozen (want : ℕ → ℕ) (start : ℕ) (xs : List ℕ) :
    xs.foldl (compareOne want) (start,false) = (start,false) := by
  induction xs with
  | nil => rfl
  | cons z xs ih => exact ih

/-- A failed result gives a counterexample with the correct absolute
address and a guarantee that every earlier word was compared. -/
theorem first_mismatch (want : ℕ → ℕ) (start : ℕ) (xs : List ℕ) :
    let r := xs.foldl (compareOne want) (start,true)
    (r = (start+xs.length,true) ∧ Agrees want start xs xs.length) ∨
      ∃ j < xs.length, r = (start+j,false) ∧ Agrees want start xs j ∧
        xs[j]? ≠ some (want (start+j)) := by
  induction xs generalizing start with
  | nil => exact .inl ⟨rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | cons z xs ih =>
    rw [List.foldl_cons,List.length_cons]
    by_cases same : want start = z
    · have step : compareOne want (start,true) z = (start+1,true) := by
        simp [compareOne,same]
      rw [step]
      rcases ih (start+1) with ⟨pass,all⟩ | ⟨i,lt,bad,pre,miss⟩
      · exact .inl ⟨pass.trans (by rw [show start+1+xs.length = start+(xs.length+1) by omega]),
          agrees_cons want start z xs _ same all⟩
      · refine .inr ⟨i+1,Nat.succ_lt_succ lt,?_,agrees_cons want start z xs i same pre,?_⟩
        · exact bad.trans (by rw [show start+1+i = start+(i+1) by omega])
        · rw [List.getElem?_cons_succ,show start+(i+1) = start+1+i by omega]
          exact miss
    · have step : compareOne want (start,true) z = (start,false) := by
        simp [compareOne,same]
      rw [step,frozen]
      refine .inr ⟨0,Nat.succ_pos _,rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim,?_⟩
      exact fun h => same (Option.some.inj h).symm

theorem compare_ok (want : ℕ → ℕ) (start : ℕ) (xs : List ℕ) :
    (xs.foldl (compareOne want) (start,true)).2 = true ↔ Agrees want start xs xs.length := by
  rcases first_mismatch want start xs with ⟨pass,all⟩ | ⟨j,lt,bad,_,miss⟩
  · rw [pass]
    exact iff_of_true rfl all
  · rw [bad]
    exact iff_of_false (by intro h; cases h) (fun all => miss (all j lt))

end HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
