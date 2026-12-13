import MathProofs.SchreierDipole.Transfer.NormalizerPeriod

/- Adapted from the PR 155 checkpoint NormalizingSubgroup.lean. -/
namespace SchreierDipole.Transfer
namespace CenterNormalizer
universe u
variable {X : Type u}
def subgroupNormalizerAut (P : Subgroup (Equiv.Perm X))
    (F : Equiv.Perm X) (hF : F ∈ (Subgroup.normalizer P)) : P ≃* P where
  toFun p := ⟨conjP F p, (Subgroup.mem_normalizer_iff.mp hF p).mp p.property⟩
  invFun p := ⟨conjP F⁻¹ p,
    (Subgroup.mem_normalizer_iff.mp (inv_mem hF) p).mp p.property⟩
  left_inv p := by
    apply Subtype.ext
    change conjP F⁻¹ (conjP F ↑p) = ↑p
    simp [conjP, mul_assoc]
  right_inv p := by
    apply Subtype.ext
    change conjP F (conjP F⁻¹ ↑p) = ↑p
    simp [conjP, mul_assoc]
  map_mul' p q := by
    apply Subtype.ext
    change conjP F ((↑p : Equiv.Perm X) * ↑q) = conjP F ↑p * conjP F ↑q
    simp [conjP, mul_assoc]

theorem normalized_perm_exact_dyadic [Finite X]
    (P : Subgroup (Equiv.Perm X)) (hp : IsPGroup 2 P)
    (trans : ∀ x y, ∃ p : P, p.val x = y)
    (F : Equiv.Perm X) (hF : F ∈ (Subgroup.normalizer P)) (nx : Nonempty X) :
    ∃ y j, AffineTwo.iter F (2^j) y = y ∧
      ∀ s, 0 < s → s < 2^j → AffineTwo.iter F s y ≠ y := by
  let T := subgroupNormalizerAut P F hF
  apply normalizer_exact_dyadic hp P.subtype Subtype.val_injective trans F T _ nx
  intro p x
  change F (p.val x) = F (p.val (F.symm (F x)))
  rw [Equiv.symm_apply_apply]

end CenterNormalizer
end SchreierDipole.Transfer
