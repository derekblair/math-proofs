import Mathlib

namespace JumpFullOrderAudit

open scoped BigOperators

/-- Expanding the contribution of all selected subsets of one bump set. -/
theorem bump_subset_transform {α R : Type*} [DecidableEq α] [CommSemiring R]
    (B : Finset α) (z : R) :
    (∑ S ∈ B.powerset, z^S.card) = (1+z)^B.card := by
  simpa [add_comm] using (Finset.prod_add (fun _ : α => z) (fun _ => (1:R)) B).symm

/-- Signed inclusion-exclusion picks exactly the assignments using the full
rank domain. A is the set of ranks actually used by one assignment. -/
theorem signed_covering_domain {α : Type*} [DecidableEq α] (U A : Finset α)
    (hA : A ⊆ U) :
    (∑ S ∈ U.powerset.filter (fun S => A ⊆ S), (-1:ℤ)^(U.card-S.card)) =
      if A = U then 1 else 0 := by
  have hs : ∀ S ∈ U.powerset.filter (fun S => A ⊆ S), S ⊆ U :=
    fun S h => Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  have hF :
      (∑ S ∈ U.powerset.filter (fun S => A ⊆ S), (-1:ℤ)^(U.card-S.card)) =
        ∑ T ∈ (U \ A).powerset, (-1:ℤ)^T.card := by
    refine Finset.sum_bij (fun S _ => U \ S) ?_ ?_ ?_ ?_
    · intro S hS
      apply Finset.mem_powerset.mpr
      intro x hx
      obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hu, fun hxA => hn ((Finset.mem_filter.mp hS).2 hxA)⟩
    · intro S hS T hT he
      calc
        S = U \ (U \ S) := (Finset.sdiff_sdiff_eq_self (hs S hS)).symm
        _ = U \ (U \ T) := by rw [he]
        _ = T := Finset.sdiff_sdiff_eq_self (hs T hT)
    · intro T hT
      have ht := Finset.mem_powerset.mp hT
      refine ⟨U \ T, ?_, Finset.sdiff_sdiff_eq_self (ht.trans Finset.sdiff_subset)⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hA hx, fun hxT => (Finset.mem_sdiff.mp (ht hxT)).2 hx⟩
    · intro S hS
      rw [Finset.card_sdiff_of_subset (hs S hS)]
  rw [hF]
  by_cases h : A=U
  · simp [h]
  · have hn : (U \ A).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e =>
      h (hA.antisymm (Finset.sdiff_eq_empty_iff_subset.mp e))
    rw [ite_eq_right h]
    exact Finset.sum_powerset_neg_one_pow_card_of_nonempty hn

/-- The exact integer identity behind factorial-normalized gap shuffles. -/
theorem normalize_one_gap (a b : ℕ) :
    (a+b).choose a * a.factorial * b.factorial = (a+b).factorial := by
  simpa using Nat.choose_mul_factorial_mul_factorial
    (n := a+b) (k := a) (by omega)

#print axioms bump_subset_transform
#print axioms signed_covering_domain
#print axioms normalize_one_gap

end JumpFullOrderAudit
