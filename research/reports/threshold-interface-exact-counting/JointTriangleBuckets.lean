import Lean

namespace JointTriangleBuckets

theorem threshold_of_predecessor (s p c : Int) (hpc : p ≤ c)
    (gap : s ≤ c → s ≤ p) :
    (s ≤ c ↔ s ≤ p) ∧
    (s < c ↔ if p = c then s < p else s ≤ p) := by
  have hweak : s ≤ c ↔ s ≤ p := ⟨gap, fun h => Int.le_trans h hpc⟩
  refine ⟨hweak, ?_⟩
  by_cases he : p = c
  · simp [he]
  · have hp : p < c := by omega
    simp only [he, if_false]
    omega

theorem bucket_classification {I : Type} (left right : I → Nat) (good : I → Prop)
    (hlo : ∀ i, left i < right i → good i)
    (hhi : ∀ i, right i < left i → ¬ good i) :
    (∀ i, good i) ↔
    (∀ i, left i < right i) ∨
      ((∃ i, left i = right i) ∧ (∀ i, good i)) := by
  classical
  constructor
  · intro all
    by_cases same : ∃ i, left i = right i
    · exact Or.inr ⟨same, all⟩
    · apply Or.inl
      intro i
      have hne : left i ≠ right i := fun he => same ⟨i, he⟩
      have hnot : ¬ (right i < left i) := fun hg => hhi i hg (all i)
      omega
  · intro both
    cases both with
    | inl far => exact fun i => hlo i (far i)
    | inr fringe => exact fringe.2

theorem first_tie_unique (ties : Nat → Prop) (j k : Nat)
    (hj : ties j ∧ ∀ i < j, ¬ ties i)
    (hk : ties k ∧ ∀ i < k, ¬ ties i) : j = k := by
  by_cases h : j < k
  · exact False.elim (hk.2 j h hj.1)
  · by_cases h' : k < j
    · exact False.elim (hj.2 k h' hk.1)
    · omega

theorem positive_barycentric_preserves_strict (u v t : Int)
    (hu : 0 ≤ u) (hv : 0 < v) (ht : 0 < t) : 0 < u + t*v := by
  exact Int.add_pos_of_nonneg_of_pos hu (Int.mul_pos ht hv)

#print axioms threshold_of_predecessor
#print axioms bucket_classification
#print axioms first_tie_unique
#print axioms positive_barycentric_preserves_strict
end JointTriangleBuckets
