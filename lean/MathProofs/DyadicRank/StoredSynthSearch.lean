import MathProofs.DyadicRank.StoredSynthRound

/-! Search successive scratch sizes. After the first hit, increasing
the upper bound changes neither the program nor the test counter. -/
namespace DyadicRank.StoredSynth
open StoredJet (Program)
variable {n p q : ℕ} {P : Program n p}

def search (t : Table n p q) : ℕ → Trial (Program n p)
  | 0 => round t 0
  | k+1 =>
    let u := search t k
    match u.1 with
    | some x => (some x,u.2)
    | none =>
      let w := round t (k+1)
      (w.1,u.2+w.2)

theorem search_some (t : Table n p q) (k : ℕ) (h : (search t k).1 = some P) :
    Valid t P ∧ P.k ≤ k := by
  induction k with
  | zero =>
    rw [search] at h
    exact (round_some _ _ h).imp_right Eq.le
  | succ k ih =>
    cases e : (search t k).1 with
    | none =>
      simp only [search,e] at h
      exact (round_some _ _ h).imp_right Eq.le
    | some y =>
      simp only [search,e,Option.some.injEq] at h
      exact (ih (e.trans (congrArg some h))).imp_right (fun a => a.trans (Nat.le_succ _))

theorem search_hit (t : Table n p q) (h : Valid t P) : (search t P.k).1 ≠ none := by
  have hr := round_hit t h
  generalize P.k = k at hr ⊢
  cases k with
  | zero => exact hr
  | succ k =>
    cases e : (search t k).1 with
    | none => simpa only [search,e] using hr
    | some y => simp [search,e]

theorem stable (t : Table n p q) {i j : ℕ} (h : (search t i).1 = some P) (hij : i ≤ j) :
    search t j = search t i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [search,ih]
    exact Prod.ext (by simp only [h]) (by simp only [h])

def trials (s : ℕ) : ℕ → ℕ
  | 0 => capacity s 0
  | k+1 => trials s k + capacity s (k+1)

theorem search_bound (t : Table n p q) (k : ℕ) :
    (search t k).2 ≤ trials ((2+p)*n) k := by
  induction k with
  | zero => exact round_bound t 0
  | succ k ih =>
    cases e : (search t k).1 with
    | none =>
      simp only [search,e,trials]
      exact Nat.add_le_add ih (round_bound t _)
    | some y =>
      simp only [search,e,trials]
      exact ih.trans (Nat.le_add_right _ _)

end DyadicRank.StoredSynth
