import AffineTwoGroup
namespace AffineTwoGroup

variable {G X : Type*} [CommGroup G]

theorem affine_of_abelian_transitive [Finite G]
    (hp : IsPGroup 2 G)
    (S : G →* Equiv.Perm X) (faith : Function.Injective S)
    (trans : ∀ x y, ∃ g, S g x = y)
    (F : Equiv.Perm X) (T : G ≃* G)
    (norm : ∀ g x, F (S g x) = S (T g) (F x)) (x : X) :
    ∃ y j, AffineTwo.iter F (2^j) y = y ∧
      ∀ s, 0 < s → s < 2^j → AffineTwo.iter F s y ≠ y := by
  have free : ∀ g, S g x = x → g = 1 := by
    intro g hg
    apply faith
    apply Equiv.ext
    intro z
    obtain ⟨b, rfl⟩ := trans x z
    calc
      S g (S b x) = S (g*b) x := by rw [map_mul]; rfl
      _ = S (b*g) x := by rw [mul_comm]
      _ = S b (S g x) := by rw [map_mul]; rfl
      _ = S 1 (S b x) := by rw [hg, map_one]; rfl
  have evInj : Function.Injective (fun g : G => S g x) := by
    intro g h he
    change (S g) x = (S h) x at he
    have H : S (h⁻¹*g) x = x := by
      rw [map_mul, Equiv.Perm.mul_apply, he, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    have HH := free _ H
    exact (inv_mul_eq_one.mp HH).symm
  obtain ⟨b, hb⟩ := trans x (F x)
  let L : Additive G ≃+ Additive G := T.toAdditive
  have H : IsPGroup 2 (Multiplicative (Additive G)) := hp
  obtain ⟨z,j,hz,hmin⟩ := concrete_exact_dyadic H L (Additive.ofMul b)
  let ev : Additive G → X := fun q => S (Additive.toMul q) x
  have intertwine : ∀ q, F (ev q) = ev (L q + Additive.ofMul b) := by
    intro q
    change F (S (Additive.toMul q) x) = S (T (Additive.toMul q) * b) x
    rw [norm, ← hb, map_mul]
    rfl
  have hit : ∀ n q, AffineTwo.iter F n (ev q) =
      ev (AffineTwo.iter (fun z => L z + Additive.ofMul b) n q) := by
    intro n
    induction n with
    | zero => intro q; rfl
    | succ n ih =>
      intro q
      rw [AffineTwo.iter, AffineTwo.iter, ih, intertwine]
  refine ⟨ev z,j,(hit _ z).trans (congrArg ev hz),?_⟩
  intro s hs hsj H'
  rw [hit] at H'
  exact hmin s hs hsj (evInj H')

#print axioms affine_of_abelian_transitive
end AffineTwoGroup

