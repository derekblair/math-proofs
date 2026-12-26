import Mathlib

namespace HasseStarForest.BoundedChain

variable {m n : ℕ} (base : ℕ) (cost : ℕ → ℕ → ℕ) (x : ℕ → ℕ)

/-- At position i the ternary test reads the old sum, x i, and the new sum.
Use cost i h = h, D i - h, or 1 + h for starts, ends, or denominators. -/
def Tests (q : Fin (m + 1) → Fin (n + 1)) : Prop :=
  (q 0).val = base ∧ ∀ i : Fin m,
    (q i.succ).val = (q i.castSucc).val + cost i.val (x i.val)

def partialSum (k : ℕ) := base + ∑ i ∈ Finset.range k, cost i (x i)

theorem spec (q : Fin (m + 1) → Fin (n + 1)) :
    Tests base cost x q ↔ ∀ j, (q j).val = partialSum base cost x j.val := by
  constructor
  · rintro ⟨h, ht⟩ j
    induction j using Fin.induction with
    | zero => simpa [partialSum] using h
    | succ i ih =>
      rw [ht i, ih]
      simp [partialSum, Finset.sum_range_succ, Nat.add_assoc]
  · intro h
    exact ⟨by simpa [partialSum] using h 0, fun i => by
      rw [h, h]
      simp [partialSum, Finset.sum_range_succ, Nat.add_assoc]⟩

/-- The final bound is both necessary and sufficient. There are m ternary
steps and one initialization, with a unique bounded witness. -/
theorem unique_iff :
    (∃! q : Fin (m + 1) → Fin (n + 1), Tests base cost x q) ↔
      partialSum base cost x m ≤ n := by
  constructor
  · rintro ⟨q, h, _⟩
    have ht := (spec base cost x q).mp h (Fin.last m)
    rw [Fin.val_last] at ht
    rw [← ht]
    exact Nat.le_of_lt_succ (q (Fin.last m)).isLt
  · intro h
    have hb (j : Fin (m + 1)) : partialSum base cost x j.val ≤ n := by
      apply le_trans _ h
      apply Nat.add_le_add_left
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_of_lt_succ j.isLt))
    refine ⟨fun j => ⟨_, Nat.lt_succ_of_le (hb j)⟩, (spec _ _ _ _).mpr (fun _ => rfl), ?_⟩
    intro q hq
    exact funext fun j => Fin.ext ((spec _ _ _ _).mp hq j)

end HasseStarForest.BoundedChain
