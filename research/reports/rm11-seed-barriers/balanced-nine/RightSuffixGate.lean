import Lean

namespace RightSuffixGate

abbrev Key := BitVec 7

/-- The list recurrence for exact suffix size and exact outside cost. -/
def reach (cost : Key → Nat) : List Key → Nat → Nat → Key → Key → Prop
  | [], n, q, a, b => n = 0 ∧ q = 0 ∧ a = b
  | x :: xs, n, q, a, b =>
      reach cost xs n q a b ∨
      (0 < n ∧ cost x ≤ q ∧ reach cost xs (n - 1) (q - cost x) (a ^^^ x) b)

def spent (cost : Key → Nat) (ys : List Key) : Nat := (ys.map cost).sum

theorem reachable_of_sublist (cost : Key → Nat) (hs : ys.Sublist xs) (a : Key) :
    reach cost xs ys.length (spent cost ys) a (ys.foldl (· ^^^ ·) a) := by
  induction hs generalizing a with
  | slnil => exact ⟨rfl, rfl, rfl⟩
  | cons x _ ih => exact Or.inl (ih a)
  | cons_cons x _ ih =>
    refine Or.inr ⟨by simp, ?_, ?_⟩
    · simp [spent]
    · simpa [spent] using ih (a ^^^ x)

theorem sublist_of_reachable (cost : Key → Nat) {xs : List Key}
    {n q : Nat} {a b : Key} (h : reach cost xs n q a b) :
    ∃ ys, ys.Sublist xs ∧ ys.length = n ∧ spent cost ys = q ∧ ys.foldl (· ^^^ ·) a = b := by
  induction xs generalizing n q a b with
  | nil =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨[], .slnil, rfl, rfl, rfl⟩
  | cons x xs ih =>
    rcases h with h | ⟨hn, hq, h⟩
    · obtain ⟨ys, hs, hl, hc, hb⟩ := ih h
      exact ⟨ys, .cons x hs, hl, hc, hb⟩
    · obtain ⟨ys, hs, hl, hc, hb⟩ := ih h
      refine ⟨x :: ys, .cons_cons x hs, ?_, ?_, hb⟩
      · simp only [List.length_cons]
        omega
      · simp [spent] at hc ⊢
        omega

theorem rejected_excludes_completion (cost : Key → Nat) (xs : List Key)
    (n q : Nat) (a : Key) (available : Nat → Key → Prop)
    (h : ∀ c, c ≤ q → ∀ b, available (q - c) b → ¬ reach cost xs n c a b)
    (hs : ys.Sublist xs) (hn : ys.length = n) (hc : spent cost ys ≤ q) :
    ¬ available (q - spent cost ys) (ys.foldl (· ^^^ ·) a) := by
  intro hav
  apply h _ hc _ hav
  rw [← hn]
  exact reachable_of_sublist cost hs a

#print axioms reachable_of_sublist
#print axioms sublist_of_reachable
#print axioms rejected_excludes_completion

end RightSuffixGate
