import MathProofs.SchreierDipole.Transfer.MarkedQuotientChart

/- Adapted from the PR 155 checkpoint TwoShoreAction.lean. -/
namespace SchreierDipole.Transfer
namespace TwoShoreAction
universe u v w
variable {X : Type u} {Y : Type v} {C : Type w}

def shorePerm (l r : Equiv.Perm X) : Equiv.Perm (X ⊕ X) where
  toFun := Sum.map l r
  invFun := Sum.map l.symm r.symm
  left_inv z := by cases z <;> simp
  right_inv z := by cases z <;> simp

def shoreAction (K : Subgroup (Equiv.Perm X)) : (K × K) →* Equiv.Perm (X ⊕ X) where
  toFun q := shorePerm q.1 q.2
  map_one' := by ext z; cases z <;> rfl
  map_mul' p q := by ext z; cases z <;> rfl

def matchPerm (f : Equiv.Perm X) : Equiv.Perm (X ⊕ X) where
  toFun z := z.elim (fun x => Sum.inr (f x)) (fun x => Sum.inl (f.symm x))
  invFun z := z.elim (fun x => Sum.inr (f x)) (fun x => Sum.inl (f.symm x))
  left_inv z := by cases z <;> simp
  right_inv z := by cases z <;> simp

theorem match_inv (f : Equiv.Perm X) : (matchPerm f)⁻¹ = matchPerm f := rfl

theorem match_normalizes (K : Subgroup (Equiv.Perm X))
    (f : Equiv.Perm X) (hf : f ∈ (Subgroup.normalizer K)) :
    matchPerm f ∈ Subgroup.normalizer (shoreAction K).range := by
  let A := shoreAction K
  let M := matchPerm f
  have forward : ∀ g ∈ A.range, CenterNormalizer.conjP M g ∈ A.range := by
    rintro g ⟨⟨l,r⟩,rfl⟩
    let l' : K := ⟨CenterNormalizer.conjP f⁻¹ r,
      (Subgroup.mem_normalizer_iff.mp (inv_mem hf) r).mp r.property⟩
    let r' : K := ⟨CenterNormalizer.conjP f l,
      (Subgroup.mem_normalizer_iff.mp hf l).mp l.property⟩
    refine ⟨(l',r'), ?_⟩
    ext z
    cases z <;> rfl
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  change g ∈ A.range ↔ CenterNormalizer.conjP M g ∈ A.range
  constructor
  · apply forward
  · intro hg
    have h := forward _ hg
    have he : CenterNormalizer.conjP M (CenterNormalizer.conjP M g) = g := by
      calc
        _ = CenterNormalizer.conjP M⁻¹ (CenterNormalizer.conjP M g) := by rw [show M⁻¹ = M from match_inv f]
        _ = g := by simp [CenterNormalizer.conjP, mul_assoc]
    exact he ▸ h

theorem prod_two (K : Type*) [Group K] (hp : IsPGroup 2 K) : IsPGroup 2 (K×K) := by
  intro g
  obtain ⟨a,ha⟩ := hp g.1
  obtain ⟨b,hb⟩ := hp g.2
  refine ⟨a+b, ?_⟩
  apply Prod.ext
  · change g.1^(2^(a+b):Nat) = 1
    rw [Nat.pow_add, pow_mul, ha, one_pow]
  · change g.2^(2^(a+b):Nat) = 1
    rw [Nat.add_comm a b, Nat.pow_add, pow_mul, hb, one_pow]

theorem shoreAction_pgroup (K : Subgroup (Equiv.Perm X)) (hp : IsPGroup 2 K) :
    IsPGroup 2 (shoreAction K).range :=
  (prod_two K hp).of_surjective (shoreAction K).rangeRestrict
    (shoreAction K).rangeRestrict_surjective

theorem two_shore_quotient_lift [Finite X]
    (E : C → (X ⊕ X) → (X ⊕ X) → Prop) (cs : Nat → C)
    (proj : X → Y) (a : C → Equiv.Perm X) (b : C → Equiv.Perm Y)
    (x : X) (k : Nat) (K : Subgroup (Equiv.Perm X))
    (hp : IsPGroup 2 K) (norm : ∀ c, a c ∈ (Subgroup.normalizer K))
    (fixed : ∀ g : K, ∀ y, proj (g.val y) = proj y)
    (trans : ∀ y z, proj y = proj x → proj z = proj x → ∃ g : K, g.val y = z)
    (cover : ∀ c y, proj (a c y) = b c (proj y))
    (edge : ∀ c y, E c y (matchPerm (a c) y))
    (hk : 0 < k) (sym : ∀ c y z, E c y z → E c z y)
    (proper : ∀ c d y z, E c y z → E d y z → c = d)
    (digon : k = 1 → cs 0 ≠ cs 1)
    (last : FiberDyadicLaps.markedPrefix (fun c => matchPerm (b c)) cs (2^k)
      (Sum.inl (proj x)) = Sum.inl (proj x))
    (qinj : ∀ s t, s < 2^k → t < 2^k →
      FiberDyadicLaps.markedPrefix (fun c => matchPerm (b c)) cs s (Sum.inl (proj x)) =
      FiberDyadicLaps.markedPrefix (fun c => matchPerm (b c)) cs t (Sum.inl (proj x)) → s = t) :
    ∃ l, FiberDyadicLaps.Cycle E cs (2^(k+l)) (2^k) := by
  have backward : ∀ c y, proj ((a c).symm y) = (b c).symm (proj y) := by
    intro c y
    apply (b c).injective
    rw [← cover, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply FiberDyadicLaps.liftFromMarkedQuotient E cs (Sum.map proj proj) (fun c => matchPerm (a c))
    (fun c => matchPerm (b c)) (Sum.inl x) k (shoreAction K).range (shoreAction_pgroup K hp)
    (fun c => match_normalizes K (a c) (norm c)) _ _ _ edge hk sym proper digon last qinj
  · rintro ⟨g, ⟨⟨l,r⟩,rfl⟩⟩ (y|y)
    · change Sum.inl (proj (l.val y)) = Sum.inl (proj y)
      rw [fixed l y]
    · change Sum.inr (proj (r.val y)) = Sum.inr (proj y)
      rw [fixed r y]
  · rintro (y|y) (z|z) hy hz
    · have hy' : proj y = proj x := Sum.inl.inj hy
      have hz' : proj z = proj x := Sum.inl.inj hz
      obtain ⟨g,hg⟩ := trans y z hy' hz'
      exact ⟨(shoreAction K).rangeRestrict (g,1), congrArg Sum.inl hg⟩
    · cases hz
    · cases hy
    · cases hy
  · intro c y
    cases y with
    | inl y => exact congrArg Sum.inr (cover c y)
    | inr y => exact congrArg Sum.inl (backward c y)

end TwoShoreAction
end SchreierDipole.Transfer
