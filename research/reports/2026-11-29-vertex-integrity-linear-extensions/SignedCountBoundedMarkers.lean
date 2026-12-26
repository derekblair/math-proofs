import Mathlib.Tactic

namespace SignedCountBoundedMarkers

open scoped BigOperators

/-- Each saturated capacity can be witnessed by at most as many
components as its threshold. -/
theorem quota_witness {ι : Type*} [DecidableEq ι]
    (a : ι → ℕ) (S : Finset ι) (K : ℕ) (hK : K ≤ ∑ x ∈ S,a x) :
    ∃ T : Finset ι, T ⊆ S ∧ T.card ≤ K ∧ K ≤ ∑ x ∈ T,a x := by
  induction S using Finset.induction_on generalizing K with
  | empty =>
    have h : K = 0 := by simpa using hK
    subst K
    exact ⟨∅,rfl.le,by simp,by simp⟩
  | @insert x S hx ih =>
    by_cases hS : K ≤ ∑ y ∈ S,a y
    · obtain ⟨T,hT,hc,hh⟩ := ih K hS
      exact ⟨T,hT.trans (Finset.subset_insert _ _),hc,hh⟩
    · rw [Finset.sum_insert hx] at hK
      have ha : 0 < a x := by omega
      obtain ⟨T,hT,hc,he⟩ := ih (K-a x) (by omega)
      have hxT : x ∉ T := fun h => hx (hT h)
      refine ⟨insert x T,Finset.insert_subset_insert _ hT,?_,?_⟩
      · rw [Finset.card_insert_of_notMem hxT]
        omega
      · rw [Finset.sum_insert hxT]
        omega

theorem bound_nonconstant_copies {ι : Type*} (S : Finset ι)
    (used degree : ι → ℕ) (positive : ∀ i ∈ S, 1 ≤ degree i) :
    ∑ i ∈ S,used i ≤ ∑ i ∈ S,used i*degree i := by
  apply Finset.sum_le_sum
  intro i hi
  simpa using Nat.mul_le_mul_left (used i) (positive i hi)

theorem merged_endpoints_need_another_component (L b c : ℕ)
    (large : 2*b+1 ≤ L) (bound : c≤b) :
    0 < L-c := by omega

/-- Replacing one ordinary component preserves the shuffle threshold. -/
theorem slack_replacement (L b old new : ℕ)
    (large : 3*b+1 ≤ L) (bound : old ≤ b) :
    2*b+1 ≤ L-old+new := by omega

#print axioms slack_replacement
#print axioms quota_witness
#print axioms bound_nonconstant_copies
#print axioms merged_endpoints_need_another_component
end SignedCountBoundedMarkers
