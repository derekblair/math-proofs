import Mathlib

namespace URMOptimumFilter

open Finset
variable {A B C R : Type*} [CommRing R]

/-- The feasible maximum is stored independently of the signed sum. -/
structure Best (s : Finset A) (w : A → ℤ) (k : ℤ) : Prop where
  bound : ∀ x ∈ s, w x ≤ k
  attained : ∃ x ∈ s, w x = k

def mass (s : Finset A) (w : A → ℤ) (k : ℤ) (c : A → R) :=
  ∑ x ∈ s, if w x = k then c x else 0

/-- For a fixed compatible pair of states and exposed order, all pairs
of child witnesses can be combined. The destination bound is over all
incoming transitions. This identity also handles cancelling children. -/
theorem join_filter {s : Finset A} {t : Finset B} {w : A → ℤ} {v : B → ℤ}
    {a b : ℤ} (hs : Best s w a) (ht : Best t v b)
    (c : A → R) (d : B → R) (delta k : ℤ)
    (bound : ∀ x ∈ s, ∀ y ∈ t, w x + v y + delta ≤ k) :
    (∑ x ∈ s, ∑ y ∈ t, if w x + v y + delta = k then c x * d y else 0) =
      if a + b + delta = k then mass s w a c * mass t v b d else 0 := by
  obtain ⟨i,hi,ei⟩ := hs.attained
  obtain ⟨j,hj,ej⟩ := ht.attained
  have upper := bound i hi j hj
  by_cases eq : a + b + delta = k
  · rw [ite_eq_left eq, mass, mass, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    have := hs.bound x hx
    have := ht.bound y hy
    by_cases ex : w x = a
    · by_cases ey : v y = b
      · simp [ex,ey,eq]
      · simp [ey,show w x + v y + delta ≠ k by omega]
    · simp [ex,show w x + v y + delta ≠ k by omega]
  · rw [ite_eq_right eq]
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
    have := hs.bound x hx
    have := ht.bound y hy
    exact ite_eq_right (by omega)

/-- Sum over certificate fibers after filtering by matching weight.
This uses a per-matching cancellation hypothesis, independent of weight. -/
theorem root_filter (s : Finset A) (cert : A → Finset C)
    (w : A → ℤ) (k : ℤ) (c : A → C → R) (value : A → R)
    (cancel : ∀ x ∈ s, ∑ z ∈ cert x, c x z = value x) :
    (∑ x ∈ s, ∑ z ∈ cert x, if w x = k then c x z else 0) = mass s w k value := by
  refine sum_congr rfl fun x hx => ?_
  by_cases h : w x = k <;> simp [h,cancel x hx]

end URMOptimumFilter
#print axioms URMOptimumFilter.join_filter
#print axioms URMOptimumFilter.root_filter
