import MathProofs.DyadicRank.StoredBitDelivery

/-! A single bounded-word bank for the original host's pins. The
ascending pass reads the old entry before replacing it. Its counters
measure actual callback columns and bank accesses, respectively. -/
namespace DyadicRank.StoredBit.Pins

abbrev Bank (k : ℕ) := Array (Fin (2 ^ k))

def low (k x : ℕ) : Fin (2 ^ k) := ⟨x % 2 ^ k, Nat.mod_lt _ (by positivity)⟩

variable {k n : ℕ}

def load (a : Bank k) (i : ℕ) := (a[i]?.getD (low k 0)).val

structure Pass (k : ℕ) where
  bank : Bank k
  columns : ℕ
  accesses : ℕ

def visit (op : ℕ → ℕ → ℕ × ℕ) (a : Bank k) : ℕ → Pass k
  | 0 => ⟨a, 0, 0⟩
  | j + 1 =>
    let p := visit op a j
    let u := op j (load p.bank j)
    ⟨p.bank.setIfInBounds j (low k u.1), p.columns + u.2, p.accesses + 2⟩

theorem visit_spec (op : ℕ → ℕ → ℕ × ℕ) (a : Bank k) (x : ℕ → ℕ)
    (c : ℕ) (hn : n ≤ a.size)
    (hop : ∀ i < n, op i (load a i) = (x i, c))
    (hx : ∀ i < n, x i < 2 ^ k) :
    let p := visit op a n
    p.bank.size = a.size ∧ p.columns = n * c ∧ p.accesses = 2 * n ∧
      ∀ i, load p.bank i = if i < n then x i else load a i := by
  induction n with
  | zero => simp [visit]
  | succ j ih =>
    obtain ⟨hs, hc, ha, hr⟩ := ih (by omega)
      (fun i hi => hop i (by omega)) (fun i hi => hx i (by omega))
    have hj : j < (visit op a j).bank.size := by rw [hs]; omega
    have hread : load (visit op a j).bank j = load a j := by
      rw [hr, ite_eq_right (Nat.lt_irrefl _)]
    rw [visit]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Array.size_setIfInBounds, hs]
    · simp only [hread, hop j (Nat.lt_succ_self _), hc, Nat.succ_mul]
    · simp only [ha, Nat.mul_succ]
    intro i
    simp only [hread, hop j (Nat.lt_succ_self _)]
    by_cases h : j = i
    · subst i
      rw [load, Array.getElem?_setIfInBounds_self_of_lt hj, ite_eq_left (Nat.lt_succ_self _)]
      exact Nat.mod_eq_of_lt (hx j (Nat.lt_succ_self _))
    · rw [load, Array.getElem?_setIfInBounds_ne h]
      change load (visit op a j).bank i = _
      rw [hr, show (i < j) = (i < j + 1) from propext (by omega)]

end DyadicRank.StoredBit.Pins
