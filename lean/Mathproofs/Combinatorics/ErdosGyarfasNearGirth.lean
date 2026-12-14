import Mathlib

/-!
Arithmetic only: the graph proof must still identify the weighted branch
paths, show that their interiors are disjoint, and lift each listed counter
to a simple cycle. All statements use the normalization L = 2*m + 1.
-/

namespace NearGirthCounters

/-- The exclusive paths and shared paths can account for at most two
components of overlap, and their total shared length is at most three. -/
theorem overlap_count
    (m k s : ℕ)
    (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hs : k ≤ s) (hsL : s ≤ 2 * m + 1)
    (hexclusive : k * (m - 1) ≤ 2 * m + 1 - s) :
    k = 2 ∧ 2 ≤ s ∧ s ≤ 3 := by
  have hp : m - 1 + 1 = m := by omega
  have hsum : k * (m - 1) + k = k * m := by
    calc
      k * (m - 1) + k = k * (m - 1 + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      _ = k * m := by rw [hp]
  have hcap : k * m ≤ 2 * m + 1 := by omega
  have hk' : k = 2 := by
    by_contra hn
    have hthree : 3 ≤ k := by omega
    have hthreeM : 3 * m ≤ k * m := Nat.mul_le_mul_right m hthree
    omega
  refine ⟨hk', ?_, ?_⟩
  · omega
  · rw [hk'] at hexclusive
    omega

/-- With one shared path of weight one, the other path has weight one or
two. This uses an additive representation to avoid truncated subtraction. -/
theorem second_shared_weight
    (m k s t : ℕ)
    (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hs : k ≤ s) (hsL : s ≤ 2 * m + 1)
    (hexclusive : k * (m - 1) ≤ 2 * m + 1 - s)
    (hsplit : s = 1 + t) :
    k = 2 ∧ (t = 1 ∨ t = 2) := by
  obtain ⟨hK, hlow, hhigh⟩ := overlap_count m k s hm hk hs hsL hexclusive
  exact ⟨hK, by omega⟩

/-- Arithmetic in the K4 overlap core. Number the two red and two blue
paths so that the triangles using the green path of weight one use the
diagonal pairs (r1,b1),(r2,b2). The triangles using green weight t use
the off-diagonal pairs. At least one weighted triangle has length L−1. -/
theorem k4_triangle_target
    (m t r1 r2 b1 b2 : ℕ)
    (hm : 2 ≤ m) (ht : t = 1 ∨ t = 2)
    (hr : r1 + r2 + t = 2 * m)
    (hb : b1 + b2 + t = 2 * m)
    (h11 : 2 * m - 1 ≤ 1 + r1 + b1)
    (h22 : 2 * m - 1 ≤ 1 + r2 + b2)
    (h12 : 2 * m - 1 ≤ t + r1 + b2)
    (h21 : 2 * m - 1 ≤ t + r2 + b1) :
    1 + r1 + b1 = 2 * m ∨
    1 + r2 + b2 = 2 * m ∨
    t + r1 + b2 = 2 * m ∨
    t + r2 + b1 = 2 * m := by
  by_contra hno
  have n11 : 1 + r1 + b1 ≠ 2 * m := fun h => hno (Or.inl h)
  have n22 : 1 + r2 + b2 ≠ 2 * m := fun h => hno (Or.inr (Or.inl h))
  have n12 : t + r1 + b2 ≠ 2 * m := fun h => hno (Or.inr (Or.inr (Or.inl h)))
  have n21 : t + r2 + b1 ≠ 2 * m := fun h => hno (Or.inr (Or.inr (Or.inr h)))
  rcases ht with ht1 | ht2
  · have d11 : r1 + b1 = 2 * m - 2 ∨ r1 + b1 = 2 * m := by omega
    have d12 : r1 + b2 = 2 * m - 2 ∨ r1 + b2 = 2 * m := by omega
    rcases d11 with d11 | d11 <;> rcases d12 with d12 | d12 <;> omega
  · have d11 : r1 + b1 = 2 * m - 2 := by omega
    have d12 : r1 + b2 = 2 * m - 3 ∨ r1 + b2 = 2 * m - 1 := by omega
    rcases d12 with d12 | d12 <;> omega

/-- Arithmetic in the parallel overlap core. The two exclusive digons
give the (r1,b1),(r2,b2) counters. A mixed quadrilateral uses both green
paths and an off-diagonal red/blue pair. -/
theorem parallel_quadrilateral_target
    (m t r1 r2 b1 b2 : ℕ)
    (hm : 2 ≤ m) (ht : t = 1 ∨ t = 2)
    (hr : r1 + r2 + t = 2 * m)
    (hb : b1 + b2 + t = 2 * m)
    (h1 : 2 * m - 1 ≤ r1 + b1)
    (h2 : 2 * m - 1 ≤ r2 + b2)
    (h12 : 2 * m - 1 ≤ 1 + t + r1 + b2)
    (h21 : 2 * m - 1 ≤ 1 + t + r2 + b1) :
    t = 1 ∧
      (1 + t + r1 + b2 = 2 * m ∨
       1 + t + r2 + b1 = 2 * m) := by
  have ht1 : t = 1 := by rcases ht with h | h <;> omega
  have hh1 : r1 + b1 = 2 * m - 1 := by omega
  have hh2 : r2 + b2 = 2 * m - 1 := by omega
  have hswap1 : b1 = r2 := by omega
  have hswap2 : b2 = r1 := by omega
  have hrlo1 : m ≤ 1 + r1 := by omega
  have hrlo2 : m ≤ 1 + r2 := by omega
  exact ⟨ht1, by omega⟩

#print axioms overlap_count
#print axioms second_shared_weight
#print axioms k4_triangle_target
#print axioms parallel_quadrilateral_target

end NearGirthCounters
