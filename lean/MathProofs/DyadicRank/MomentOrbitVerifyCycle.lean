import MathProofs.DyadicRank.MomentOrbitVerifyGate

/-! In a finite permutation two forward walks meet exactly when
their starting points are on the same cycle. -/
namespace DyadicRank.Sieve.Pinned
variable {n : ℕ} {f : Fin n → Fin n}

theorem return_step (hf : Function.Injective f) (x : Fin n) :
    ∃ d : ℕ, 0 < d ∧ f^[d] x = x := by
  have hi : ∀ k : ℕ, Function.Injective (f^[k]) := by
    intro k
    induction k with
    | zero => exact fun _ _ h => h
    | succ k ih =>
      intro a b h
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at h
      exact ih (hf h)
  obtain ⟨i,j,hij,_,he⟩ := jump_collision f x
  refine ⟨j-i,by omega,hi i ?_⟩
  rw [← Function.iterate_add_apply,Nat.add_sub_of_le hij.le,he]

theorem reaches_of_least (hf : Function.Injective f) {x y : Fin n}
    (h : leastImage f x = leastImage f y) : ∃ k : ℕ, f^[k] x = y := by
  obtain ⟨i,hi⟩ : ∃ i : ℕ, leastImage f x = f^[i] x := jumps_hit f _ _
  obtain ⟨j,hj⟩ : ∃ j : ℕ, leastImage f y = f^[j] y := jumps_hit f _ _
  obtain ⟨d,hd,he⟩ := return_step hf y
  have hm (k : ℕ) : f^[k*d] y = y := by
    induction k with
    | zero => rw [Nat.zero_mul,Function.iterate_zero_apply]
    | succ k ih => rw [Nat.succ_mul,Function.iterate_add_apply,he,ih]
  have hxy : f^[i] x = f^[j] y := hi.symm.trans (h.trans hj)
  refine ⟨j*d-j+i,?_⟩
  rw [Function.iterate_add_apply,hxy,← Function.iterate_add_apply,
    Nat.sub_add_cancel (Nat.le_mul_of_pos_right j hd),hm]

end DyadicRank.Sieve.Pinned
