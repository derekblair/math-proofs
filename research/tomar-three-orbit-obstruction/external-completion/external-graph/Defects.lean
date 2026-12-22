import Cliques
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace ForcedExternal
variable {V : Type*}

/-- Deficiency moments guarantee a vertex belonging to two of the known cliques
when 1 ≤ k ≤ 13 cliques are missing, provided the known cliques all meet. -/
theorem deficit_one_from_moments (D : Finset V) (d : V → ℤ) {k : ℤ}
    (hk : 1 ≤ k) (hk' : k ≤ 13)
    (hRange : ∀ v ∈ D, 0 ≤ d v ∧ d v ≤ 3)
    (h1 : (∑ v ∈ D, d v) = 13*k)
    (h2 : (∑ v ∈ D, d v*(d v-1)) = k*(k-1)) :
    ∃ v ∈ D, d v = 1 := by
  classical
  by_contra hno
  have hpoint : ∀ v ∈ D, d v ≤ d v*(d v-1) := by
    intro v hv
    have ⟨lo,hi⟩ := hRange v hv
    have hv' : d v ≠ 1 := fun e => hno ⟨v,hv,e⟩
    have cases : d v=0 ∨ d v=2 ∨ d v=3 := by omega
    rcases cases with u|u|u <;> simp [u]
  have H := Finset.sum_le_sum hpoint
  rw [h1,h2] at H
  have hs := mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ 13-k by omega)
  nlinarith

theorem equality_fourteen_deficits (D : Finset V) (d : V → ℤ)
    (hRange : ∀ v ∈ D, 0 ≤ d v ∧ d v ≤ 3)
    (h1 : (∑ v ∈ D, d v) = 182)
    (h2 : (∑ v ∈ D, d v*(d v-1)) = 182)
    (hNo : ∀ v ∈ D, d v ≠ 1) :
    ∀ v ∈ D, d v = 0 ∨ d v = 2 := by
  have hpoint : ∀ v ∈ D, 0 ≤ d v*(d v-1)-d v := by
    intro v hv
    have ⟨lo,hi⟩ := hRange v hv
    have hv' := hNo v hv
    have cases : d v=0 ∨ d v=2 ∨ d v=3 := by omega
    rcases cases with u|u|u <;> simp [u]
  have hz : (∑ v ∈ D, (d v*(d v-1)-d v)) = 0 := by
    simp [Finset.sum_sub_distrib,h1,h2]
  intro v hv
  have hzv := (Finset.sum_eq_zero_iff_of_nonneg hpoint).mp hz v hv
  have ⟨lo,hi⟩ := hRange v hv
  have hv' := hNo v hv
  have cases : d v=0 ∨ d v=2 ∨ d v=3 := by omega
  rcases cases with u|u|u
  · exact Or.inl u
  · exact Or.inr u
  · simp [u] at hzv

/-- The two Steiner divisibility conditions already exclude 10, 11, and 12. -/
theorem steiner_not_ten_to_twelve (m n r : ℕ)
    (l : 10 ≤ m) (u : m ≤ 12) (prep : 2*r = m-1)
    (total : 6*n = m*(m-1)) : False := by
  have h : m=10 ∨ m=11 ∨ m=12 := by omega
  rcases h with e|e|e <;> subst m <;> omega

#print axioms deficit_one_from_moments
#print axioms equality_fourteen_deficits
#print axioms steiner_not_ten_to_twelve
end ForcedExternal
