
namespace AgrawalIV1

def CoarseBlockOK (i : ℕ) : Prop :=
  ∀ j : Fin (Nat.sqrt (coarseIntensityCap i-1)+1),
    let J := j.val+1
    (coarseSecantRow i J 10:ℤ) ≤ tangentNumerator (39/64) (rateScaled 10) ∧
    (coarseSecantRow i J 32:ℤ) ≤ min (tangentNumerator (39/64) (rateScaled 32))
      (tangentNumerator (29/32) (rateScaled 32)) ∧
    (coarseSecantRow i J 56:ℤ) ≤ tangentNumerator (29/32) (rateScaled 56)

instance (i : ℕ) : Decidable (CoarseBlockOK i) := by unfold CoarseBlockOK; infer_instance

theorem coarseGuard_of_all_blocks (h : ∀ i : Fin 210, CoarseBlockOK i.val) :
    CoarseSecantGuard (39/64) (29/32) := by
  intro i hi j hj _ hcap
  have hJ : j-1 ≤ Nat.sqrt (coarseIntensityCap i-1) := by
    apply Nat.le_sqrt.2
    rw [← pow_two]
    omega
  let jj : Fin (Nat.sqrt (coarseIntensityCap i-1)+1) := ⟨j-1,by omega⟩
  have hh := h ⟨i,hi⟩ jj
  dsimp only [jj] at hh
  rwa [Nat.sub_add_cancel (by omega : 1≤j)] at hh

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem firstTwelveCoarseBlocks : ∀ i : Fin 12, CoarseBlockOK i.val := by
  decide +kernel

#print axioms coarseGuard_of_all_blocks
#print axioms firstTwelveCoarseBlocks
end AgrawalIV1
