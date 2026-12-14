import CubicDifference

namespace OrderTwoSlit
variable {Q : Type*} [AddCommGroup Q]

noncomputable def collisionWeight (u v : Q) : Nat := by
  classical
  exact (if u = v+v then 3 else 0) + (if u = -v then 3 else 0) +
    (if v = u+u then 1 else 0) + (if u+u = v+v+v then 1 else 0) +
    (if u = v+v+v then 1 else 0)

theorem nonzero_norm_mixed_budget (u v : Q) (hu : u ≠ 0)
    (half : Function.Injective (fun z : Q => z+z)) : collisionWeight u v ≤ 7 := by
  classical
  have h2u : u+u ≠ 0 := fun h => hu (half (by simpa using h))
  unfold collisionWeight
  by_cases h1 : u=v+v <;> by_cases h2 : u= -v
  · have h3 : v+v+v=0 := by
      calc
        _ = (v+v)+v := rfl
        _ = u+v := by rw [← h1]
        _ = 0 := by rw [h2,neg_add_cancel]
    have h4 : u+u ≠ v+v+v := by simpa [h3] using h2u
    have h5 : u ≠ v+v+v := by simpa [h3] using hu
    simp only [if_pos h1,if_pos h2,if_neg h4,if_neg h5]
    split <;> decide
  · simp only [if_pos h1,if_neg h2]
    split <;> split <;> split <;> decide
  · simp only [if_neg h1,if_pos h2]
    split <;> split <;> split <;> decide
  · simp only [if_neg h1,if_neg h2]
    split <;> split <;> split <;> decide


noncomputable def activeTargets {F : Type*} (u v : Q)
    (a : Fin 3 → F) (b : Fin 3 → F) (c d e : F) : List F := by
  classical
  exact (if u=v+v then List.ofFn a else []) ++
        (if u= -v then List.ofFn b else []) ++
        (if v=u+u then [c] else []) ++
        (if u+u=v+v+v then [d] else []) ++
        (if u=v+v+v then [e] else [])

theorem activeTargets_length {F : Type*} (u v : Q)
    (a : Fin 3 → F) (b : Fin 3 → F) (c d e : F) :
    (activeTargets u v a b c d e).length = collisionWeight u v := by
  classical
  unfold activeTargets collisionWeight
  simp only [List.length_append]
  split <;> split <;> split <;> split <;> split <;> simp [*]

theorem avoid_active_targets {F : Type*} [AddCommGroup F] (T : F ≃+ F)
    (u v : Q) (a : Fin 3 → F) (b : Fin 3 → F) (c d e : F)
    (hu : u ≠ 0) (half : Function.Injective (fun z : Q => z+z))
    (hc : ∀ z, cub T z = z)
    (start : Fin 8 → F) (hinj : Function.Injective (fun i => difference T (start i))) :
    ∃ i, ∀ y ∈ activeTargets u v a b c d e, difference T (start i) ≠ y := by
  let L := activeTargets u v a b c d e
  have hs : L.length < 8 := by
    exact Nat.lt_succ_of_le ((activeTargets_length u v a b c d e).trans_le (nonzero_norm_mixed_budget u v hu half))
  obtain ⟨i,h⟩ := avoid_gaps T hs start hinj (fun _ => false) (fun j => L.get j) hc
  refine ⟨i,?_⟩
  intro y hy
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hy
  exact hj ▸ h j

#print axioms nonzero_norm_mixed_budget
#print axioms avoid_active_targets
end OrderTwoSlit
