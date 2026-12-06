import Mathlib

/-!
# Cancellation of a direct factor of order two

This is a foundational lemma for exact group-count comparisons, not a new result
in cancellation theory. The proof uses a central section, not Krull–Schmidt.
-/

namespace GroupCountCancellation

universe u v w

variable {G : Type u} {H : Type v} {C : Type w}
variable [Group G] [Group H] [CommGroup C]

private def leftRestriction (f : G × C →* C) : G →* C :=
  f.comp (MonoidHom.inl G C)

private theorem split_apply (f : G × C →* C) (g : G) (c : C) :
    f (g, c) = leftRestriction f g * f (1, c) := by
  have he : ((g, (1 : C)) : G × C) * ((1, c) : G × C) = (g, c) := by
    ext <;> simp
  calc
    f (g, c) = f (((g, (1 : C)) : G × C) * ((1, c) : G × C)) := congrArg f he.symm
    _ = leftRestriction f g * f (1, c) := f.map_mul (g, 1) (1, c)

private noncomputable def kernelRightId (f : G × C →* C)
    (hf : ∀ c : C, f (1, c) = c) : G ≃* f.ker where
  toFun g := ⟨(g, (leftRestriction f g)⁻¹), by
    apply MonoidHom.mem_ker.mpr
    rw [split_apply, hf, mul_inv_cancel]⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨g, c⟩, hc⟩
    have hp := MonoidHom.mem_ker.mp hc
    rw [split_apply, hf] at hp
    have he : (leftRestriction f g)⁻¹ = c := by
      calc
        (leftRestriction f g)⁻¹ = (leftRestriction f g)⁻¹ * 1 := by simp
        _ = (leftRestriction f g)⁻¹ * (leftRestriction f g * c) := by rw [hp]
        _ = c := by simp [← mul_assoc]
    apply Subtype.ext
    exact Prod.ext rfl he
  map_mul' := by
    intro x y
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (leftRestriction f (x * y))⁻¹ =
        (leftRestriction f x)⁻¹ * (leftRestriction f y)⁻¹
      rw [map_mul, mul_inv_rev, mul_comm]

private def kernelRightTrivial (f : G × C →* C)
    (hf : ∀ c : C, f (1, c) = 1) : (leftRestriction f).ker × C ≃* f.ker where
  toFun x := ⟨(x.1.val, x.2), by
    apply MonoidHom.mem_ker.mpr
    rw [split_apply, hf, MonoidHom.mem_ker.mp x.1.property, one_mul]⟩
  invFun x := (⟨x.val.1, by
    apply MonoidHom.mem_ker.mpr
    have hp := MonoidHom.mem_ker.mp x.property
    rcases x with ⟨⟨g, c⟩, hx⟩
    change leftRestriction f g = 1
    rw [split_apply, hf, mul_one] at hp
    exact hp⟩, x.val.2)
  left_inv := by
    intro x
    apply Prod.ext
    · exact Subtype.ext rfl
    · rfl
  right_inv x := Subtype.ext (Prod.ext rfl rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext rfl rfl)

private noncomputable def centralSplit (p : G →* C) (s : C →* G)
    (hps : ∀ c, p (s c) = c) (hcentral : ∀ c g, g * s c = s c * g) :
    p.ker × C ≃* G := by
  let m : p.ker × C →* G :=
    { toFun := fun x => x.1.val * s x.2
      map_one' := by simp
      map_mul' := by
        intro x y
        change (x.1.val * y.1.val) * s (x.2 * y.2) =
          (x.1.val * s x.2) * (y.1.val * s y.2)
        rw [map_mul]
        calc
          _ = x.1.val * ((y.1.val * s x.2) * s y.2) := by simp only [mul_assoc]
          _ = x.1.val * ((s x.2 * y.1.val) * s y.2) := by rw [hcentral x.2 y.1.val]
          _ = _ := by simp only [mul_assoc] }
  have hit (x : p.ker × C) : p (m x) = x.2 := by
    change p (x.1.val * s x.2) = x.2
    rw [map_mul, hps, MonoidHom.mem_ker.mp x.1.property, one_mul]
  refine MulEquiv.ofBijective m ⟨?_, ?_⟩
  · intro x y h
    have hc : x.2 = y.2 := by
      simpa only [hit] using congrArg p h
    apply Prod.ext
    · apply Subtype.ext
      change x.1.val * s x.2 = y.1.val * s y.2 at h
      rw [← hc] at h
      exact mul_right_cancel h
    · exact hc
  · intro g
    have hk : g * (s (p g))⁻¹ ∈ p.ker := by
      apply MonoidHom.mem_ker.mpr
      rw [map_mul, map_inv, hps, mul_inv_cancel]
    refine ⟨(⟨g * (s (p g))⁻¹, hk⟩, p g), ?_⟩
    change (g * (s (p g))⁻¹) * s (p g) = g
    simp [mul_assoc]

private def kernelOfTransport (e : G × C ≃* H × C) :
    ((MonoidHom.snd H C).comp e.toMonoidHom).ker ≃* H where
  toFun x := (e x.val).1
  invFun h := ⟨e.symm (h, 1), by
    apply MonoidHom.mem_ker.mpr
    change (e (e.symm (h, 1))).2 = 1
    simp⟩
  left_inv := by
    intro x
    have hx := MonoidHom.mem_ker.mp x.property
    change (e x.val).2 = 1 at hx
    apply Subtype.ext
    change e.symm ((e x.val).1, 1) = x.val
    rw [← hx]
    exact e.symm_apply_apply x.val
  right_inv := by intro h; change (e (e.symm (h, 1))).1 = h; simp
  map_mul' := by
    intro x y
    exact congrArg Prod.fst (e.map_mul x.val y.val)

/-- Cancel a commutative factor whose endomorphisms are identity or trivial. -/
noncomputable def cancelRightOfEndomorphismDichotomy
    (hd : ∀ m : C →* C, (∀ c, m c = 1) ∨ (∀ c, m c = c))
    (e : G × C ≃* H × C) : G ≃* H := by
  let f : G × C →* C := (MonoidHom.snd H C).comp e.toMonoidHom
  have he : f.ker ≃* H := kernelOfTransport e
  classical
  by_cases hf : ∀ c : C, f (1, c) = 1
  ·
    let s : C →* G :=
      (MonoidHom.fst G C).comp (e.symm.toMonoidHom.comp (MonoidHom.inr H C))
    have hps (c : C) : leftRestriction f (s c) = c := by
      have hs := split_apply f (e.symm (1, c)).1 (e.symm (1, c)).2
      rw [hf, mul_one] at hs
      change f (e.symm (1, c)) = leftRestriction f (s c) at hs
      rw [← hs]
      change (e (e.symm (1, c))).2 = c
      simp
    have hcentral (c : C) (g : G) : g * s c = s c * g := by
      have hh : (g, (1 : C)) * e.symm (1, c) = e.symm (1, c) * (g, (1 : C)) := by
        apply e.injective
        simp only [map_mul, e.apply_symm_apply]
        rcases e (g, (1 : C)) with ⟨x, y⟩
        exact Prod.ext (by simp) (mul_comm y c)
      exact congrArg Prod.fst hh
    exact (centralSplit (leftRestriction f) s hps hcentral).symm.trans
      ((kernelRightTrivial f hf).trans he)
  · have hid : ∀ c : C, f (1, c) = c :=
      (hd (f.comp (MonoidHom.inr G C))).resolve_left (fun ht => hf ht)
    exact (kernelRightId f hid).trans he

abbrev C₂ := Multiplicative (ZMod 2)

private theorem c2_cases (c : C₂) : c = 1 ∨ c = Multiplicative.ofAdd (1 : ZMod 2) := by
  change c.toAdd = 0 ∨ c.toAdd = 1
  exact (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) c.toAdd

/-- Group direct-factor cancellation by C₂. No finiteness of G or H is needed. -/
noncomputable def cancelRightC2 (e : G × C₂ ≃* H × C₂) : G ≃* H := by
  refine cancelRightOfEndomorphismDichotomy ?_ e
  intro m
  let t : C₂ := Multiplicative.ofAdd (1 : ZMod 2)
  rcases c2_cases (m t) with h | h
  · left
    intro c
    rcases c2_cases c with hc | hc
    · simpa [hc]
    · exact (congrArg m hc).trans h
  · right
    intro c
    rcases c2_cases c with hc | hc
    · simpa [hc]
    · exact (congrArg m hc).trans (h.trans hc.symm)

#print axioms GroupCountCancellation.cancelRightOfEndomorphismDichotomy
#print axioms GroupCountCancellation.cancelRightC2

end GroupCountCancellation
