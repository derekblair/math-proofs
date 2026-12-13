import MathProofs.SchreierDipole.Transfer.CentralReturn

/- Adapted from the PR 155 checkpoint NormalizerPeriod.lean. -/
namespace SchreierDipole.Transfer
namespace CenterNormalizer
universe u
variable {G X : Type u} [Group G]

def conjP (f g : Equiv.Perm X) : Equiv.Perm X := f*g*f⁻¹

theorem conj_eq (f g h : Equiv.Perm X) (H : ∀ x, f (g x) = h (f x)) :
    conjP f g = h := by
  ext x
  change f (g (f.symm x)) = h x
  rw [H, Equiv.apply_symm_apply]

theorem norm_inverse (S : G →* Equiv.Perm X) (F : Equiv.Perm X) (T : G ≃* G)
    (norm : ∀ g x, F (S g x) = S (T g) (F x)) (g : G) (x : X) :
    F.symm (S g x) = S (T.symm g) (F.symm x) := by
  apply F.injective
  rw [Equiv.apply_symm_apply, norm, MulEquiv.apply_symm_apply, Equiv.apply_symm_apply]

def rangeAut (S : G →* Equiv.Perm X) (F : Equiv.Perm X) (T : G ≃* G)
    (norm : ∀ g x, F (S g x) = S (T g) (F x)) : S.range ≃* S.range where
  toFun g := ⟨conjP F g, by
    obtain ⟨h, hh⟩ := g.property
    exact ⟨T h, ((congrArg (conjP F) hh).symm.trans (conj_eq F (S h) (S (T h)) (norm h))).symm⟩⟩
  invFun g := ⟨conjP F.symm g, by
    obtain ⟨h, hh⟩ := g.property
    exact ⟨T.symm h, ((congrArg (conjP F.symm) hh).symm.trans
      (conj_eq F.symm (S h) (S (T.symm h)) (norm_inverse S F T norm h))).symm⟩⟩
  left_inv g := by
    apply Subtype.ext
    change conjP F⁻¹ (conjP F (↑g)) = ↑g
    simp [conjP, mul_assoc]
  right_inv g := by
    apply Subtype.ext
    change conjP F (conjP F⁻¹ (↑g)) = ↑g
    simp [conjP, mul_assoc]
  map_mul' g h := by
    apply Subtype.ext
    change conjP F ((↑g : Equiv.Perm X) * ↑h) = conjP F ↑g * conjP F ↑h
    simp [conjP, mul_assoc]

theorem range_norm (S : G →* Equiv.Perm X) (F : Equiv.Perm X) (T : G ≃* G)
    (norm : ∀ g x, F (S g x) = S (T g) (F x))
    (g : S.range) (x : X) :
    F (g.val x) = (rangeAut S F T norm g).val (F x) := by
  change F (g.val x) = F (g.val (F.symm (F x)))
  rw [Equiv.symm_apply_apply]

private def Assertion (n : Nat) : Prop :=
  ∀ (G X : Type u) [Group G] [Finite G] [Finite X],
    Nat.card X = n → IsPGroup 2 G →
      ∀ (S : G →* Equiv.Perm X), Function.Injective S →
      (∀ x y, ∃ g, S g x = y) →
      ∀ (F : Equiv.Perm X) (T : G ≃* G),
      (∀ g x, F (S g x) = S (T g) (F x)) →
      Nonempty X → ∃ y j, AffineTwo.iter F (2^j) y = y

private theorem inductionOnCard (n : Nat) : Assertion.{u} n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G X _ _ _ hsize hp S faith trans F T norm nx
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rcases subsingleton_or_nontrivial G with hs | ht
    · obtain ⟨x⟩ := nx
      obtain ⟨g,hg⟩ := trans x (F x)
      have h1 : g = 1 := hs.elim g 1
      refine ⟨x,0,?_⟩
      change F x = x
      rw [h1, map_one] at hg
      exact hg.symm
    · let : Nontrivial G := ht
      have surj : Function.Surjective (q S) := by
        intro z
        induction z using Quotient.inductionOn with
        | h x => exact ⟨x,rfl⟩
      let : Finite (Q S) := Finite.of_surjective _ surj
      let : Finite (action S).range :=
        Finite.of_surjective _ (action S).rangeRestrict_surjective
      have smaller : Nat.card (Q S) < n := hsize ▸ quotient_card_lt S faith 2 hp
      let Fq := descend S F T norm
      let Sq := (action S).range.subtype
      let Tq := rangeAut (action S) Fq T (descend_norm S F T norm)
      have tranq : ∀ x y, ∃ g, Sq g x = y := by
        intro x y
        obtain ⟨g,hg⟩ := quotient_transitive S trans x y
        exact ⟨(action S).rangeRestrict g,hg⟩
      obtain ⟨z,j,hr⟩ := ih _ smaller ((action S).range) (Q S) rfl
        (quotient_image_pgroup 2 hp S) Sq Subtype.val_injective tranq Fq Tq
        (range_norm (action S) Fq T (descend_norm S F T norm))
        (nx.map (q S))
      exact lift_center_return hp S F T norm z j hr

theorem normalizer_exact_dyadic [Finite G] [Finite X] (hp : IsPGroup 2 G)
    (S : G →* Equiv.Perm X) (faith : Function.Injective S)
    (trans : ∀ x y, ∃ g, S g x = y)
    (F : Equiv.Perm X) (T : G ≃* G)
    (norm : ∀ g x, F (S g x) = S (T g) (F x)) (nx : Nonempty X) :
    ∃ y j, AffineTwo.iter F (2^j) y = y ∧
      ∀ s, 0 < s → s < 2^j → AffineTwo.iter F s y ≠ y := by
  obtain ⟨y,k,h⟩ := inductionOnCard (Nat.card X) G X rfl hp S faith trans F T norm nx
  rw [AffineTwo.iter_equiv] at h
  obtain ⟨j,hj,hmin⟩ := FiberDyadicLaps.exact_dyadic_return F y k h
  exact ⟨y,j,by simpa only [AffineTwo.iter_equiv] using hj,
    by simpa only [AffineTwo.iter_equiv] using hmin⟩

end CenterNormalizer
end SchreierDipole.Transfer
