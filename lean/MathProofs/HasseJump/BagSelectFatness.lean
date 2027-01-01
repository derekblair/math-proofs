import MathProofs.HasseJump.BagSelectLayout

/-! # The numerical descent for splitting a decomposition

Count bags with multiplicity, including copies with equal contents. If a
bag keeps its size in one copy, its other copy falls below the root size.
At the largest size at least the root size where both copies shrink, this
strictly improves the profile, read from large to small. The hypotheses on
the sizes of the copies are the input from the path and subtree argument.
-/

namespace HasseJump.Frontier.Detour.Select.Fatness
open Finset

variable {ι : Type} {F : Finset ι} {a b u h : ι → ℕ} {w c r : ℕ}

/-- The three old parts have sizes a, b and u. Both copies add h names. -/
structure Bounds (a b u h w c r : ℕ) : Prop where
  left : h ≤ a
  right : h ≤ b
  added : h ≤ r
  sep : u + h ≤ c + r
  gap : c + 2*r < w

theorem Bounds.sizes {a b u h : ℕ} (ok : Bounds a b u h w c r) :
    a + u + h ≤ a + b + u ∧ b + u + h ≤ a + b + u ∧
    (a + u + h = a + b + u → b + u + h < w) ∧
    (b + u + h = a + b + u → a + u + h < w) := by
  obtain ⟨_, _, _, _, _⟩ := ok
  omega

/-- At the root, each surviving terminal set is larger than the extension. -/
theorem root_shrinks {a b u h s : ℕ} (old : w = a + b + u) (common : c ≤ u)
    (sep : u + h ≤ c + r) (gap : r < s) (left : s ≤ a + (u-c)) (right : s ≤ b + (u-c)) :
    a + u + h < w ∧ b + u + h < w := by
  omega

def count (F : Finset ι) (size : ι → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ F, if size i = m then 1 else 0

/-- A comparison at the highest changed size, with ties counted at every larger size. -/
theorem descent {old l s : ι → ℕ}
    (bounds : ∀ i ∈ F, l i ≤ old i ∧ s i ≤ old i ∧
      (l i = old i → s i < w) ∧ (s i = old i → l i < w))
    (root : ∃ i ∈ F, old i = w ∧ l i < w ∧ s i < w) :
    ∃ m ≥ w, count F l m + count F s m < count F old m ∧
      ∀ j > m, count F l j + count F s j = count F old j := by
  let shrunk := F.filter fun i => w ≤ old i ∧ l i < old i ∧ s i < old i
  obtain ⟨i, hi, ei, li, si⟩ := root
  have ne : shrunk.Nonempty := ⟨i, mem_filter.mpr ⟨hi, by rw [ei]; exact ⟨le_rfl, li, si⟩⟩⟩
  obtain ⟨d, hd, top⟩ := exists_max_image shrunk old ne
  obtain ⟨md, wd, ld, sd⟩ := mem_filter.mp hd
  have large : ∀ k ∈ F, old d < old k → l k = old k ∨ s k = old k := by
    intro k hk gt
    obtain ⟨lk, sk, _⟩ := bounds k hk
    by_contra! bad
    exact (Nat.not_le.mpr gt) (top k (mem_filter.mpr
      ⟨hk, by omega, lt_of_le_of_ne lk bad.1, lt_of_le_of_ne sk bad.2⟩))
  refine ⟨old d, wd, ?_, ?_⟩
  · unfold count
    rw [← sum_add_distrib]
    apply sum_lt_sum
    · intro k hk
      obtain ⟨lk, sk, a, b⟩ := bounds k hk
      have eq := large k hk
      split_ifs <;> omega
    · exact ⟨d, md, by simp [ne_of_lt ld, ne_of_lt sd]⟩
  intro j hj
  unfold count
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  obtain ⟨lk, sk, a, b⟩ := bounds k hk
  have eq := large k hk
  split_ifs <;> omega

theorem split_profile (ok : ∀ i ∈ F, Bounds (a i) (b i) (u i) (h i) w c r)
    (root : ∃ i ∈ F, a i + b i + u i = w ∧ a i + u i + h i < w ∧ b i + u i + h i < w) :
    let old := fun i => a i + b i + u i
    let l := fun i => a i + u i + h i
    let s := fun i => b i + u i + h i
    ∃ m ≥ w, count F l m + count F s m < count F old m ∧
      ∀ j > m, count F l j + count F s j = count F old j :=
  descent (fun i hi => (ok i hi).sizes) root

end HasseJump.Frontier.Detour.Select.Fatness
