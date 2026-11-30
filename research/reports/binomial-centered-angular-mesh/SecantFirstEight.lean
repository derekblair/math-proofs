
namespace AgrawalIV1

/-- Kernel-checkable three-rate condition on a single sample block. -/
def SecantBlockOK (i : ℕ) : Prop :=
  ∀ j : Fin (Nat.sqrt (intensityCap i-1)+1),
    let J := j.val+1
    (secantRow i J 10:ℤ) ≤ tangentNumerator (39/64) (rateScaled 10) ∧
    (secantRow i J 32:ℤ) ≤ min (tangentNumerator (39/64) (rateScaled 32))
      (tangentNumerator (29/32) (rateScaled 32)) ∧
    (secantRow i J 56:ℤ) ≤ tangentNumerator (29/32) (rateScaled 56)

instance (i : ℕ) : Decidable (SecantBlockOK i) := by unfold SecantBlockOK; infer_instance

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem firstEightSecantBlocks : ∀ i : Fin 8, SecantBlockOK i.val := by
  decide +kernel

#print axioms firstEightSecantBlocks
end AgrawalIV1
