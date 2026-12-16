import MathProofs.SchreierDipole.Wrap

/-! Three quotient coordinates for a one-site action.
No choice of fields is needed. The difference of the surviving
automorphism and the identity is surjective, hence injective. -/
namespace SchreierDipole.One

universe u
variable {F : Type u} [AddCommGroup F]

def delta (X : AddAut F) : F →+ F := X.toAddMonoidHom - AddMonoidHom.id F

structure Plane (F : Type u) [AddCommGroup F] where
  X : AddAut F
  Y : AddAut F
  a : F
  b : F
  comm : ∀ t, X (Y t) = Y (X t)
  span : ∀ t, ∃ r s, delta X r + delta Y s = t
  proper : ∀ t, t ≠ X t + a ∧ t ≠ Y t + b ∧ X t + a ≠ Y t + b
  half : ∀ t : F, ∃ s : F, s+s = t

section
variable (D : F →+ F) (U : AddAut F)

def π : F →+ F ⧸ D.range := QuotientAddGroup.mk' _

theorem π_zero (a : F) : π D a = 0 ↔ ∃ t, D t = a := by
  change QuotientAddGroup.mk a = (0 : F ⧸ D.range) ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]

theorem π_apply (a : F) : π D (D a) = 0 := (π_zero _ _).mpr ⟨a,rfl⟩

theorem onto : Function.Surjective (π D) := QuotientAddGroup.mk_surjective

theorem finite_flip {M : Type*} [Finite M] {f : M → M}
    (h : Function.Surjective f) : Function.Injective f :=
  Finite.injective_iff_surjective.mpr h

structure Factor (D : F →+ F) (U : AddAut F) where
  V : AddAut (F ⧸ D.range)
  lift : ∀ t, π D (U t) = V (π D t)
  solve : Function.Surjective (delta V)
  free : Function.Injective (delta V)

variable [Finite F]

theorem factor (comm : ∀ t, U (D t) = D (U t))
    (span : ∀ t, ∃ r s, D r + delta U s = t) : Nonempty (Factor D U) := by
  let f : (F ⧸ D.range) →+ F ⧸ D.range :=
    QuotientAddGroup.lift _ ((π D).comp U.toAddMonoidHom) (by
      intro x hx
      obtain ⟨t,rfl⟩ := AddMonoidHom.mem_range.mp hx
      rw [AddMonoidHom.mem_ker]
      change π D (U (D t)) = 0
      rw [comm,π_apply])
  have sur : Function.Surjective f := by
    intro q
    obtain ⟨x,rfl⟩ := onto D q
    obtain ⟨y,rfl⟩ := U.surjective x
    exact ⟨π D y,rfl⟩
  let V : AddAut (F ⧸ D.range) := AddEquiv.ofBijective f ⟨finite_flip sur,sur⟩
  have lift (t : F) : π D (U t) = V (π D t) := rfl
  have solve : Function.Surjective (delta V) := by
    intro q
    obtain ⟨x,rfl⟩ := onto D q
    obtain ⟨r,s,rfl⟩ := span x
    refine ⟨π D s,?_⟩
    change V (π D s) - π D s = π D (D r + (U s - s))
    rw [map_add, π_apply,zero_add,map_sub,lift]
  exact ⟨⟨V,lift,solve,finite_flip solve⟩⟩

end

namespace Plane
variable (p : Plane F)

abbrev dx := delta p.X
abbrev dy := delta p.Y
abbrev dz : F →+ F := p.X.toAddMonoidHom - p.Y.toAddMonoidHom

theorem x_id (t : F) : π p.dx (p.X t) = π p.dx t := by
  rw [← sub_eq_zero,← map_sub]
  exact π_apply p.dx t

theorem y_id (t : F) : π p.dy (p.Y t) = π p.dy t := by
  rw [← sub_eq_zero,← map_sub]
  exact π_apply p.dy t

theorem z_id (t : F) : π p.dz (p.X t) = π p.dz (p.Y t) := by
  rw [← sub_eq_zero,← map_sub]
  exact π_apply p.dz t

theorem x_nonzero : π p.dx p.a ≠ 0 := by
  intro h
  obtain ⟨t,ht⟩ := (π_zero _ _).mp h
  apply (p.proper (-t)).1
  change p.X t - t = p.a at ht
  rw [map_neg,← ht]
  abel

theorem y_nonzero : π p.dy p.b ≠ 0 := by
  intro h
  obtain ⟨t,ht⟩ := (π_zero _ _).mp h
  apply (p.proper (-t)).2.1
  change p.Y t - t = p.b at ht
  rw [map_neg,← ht]
  abel

theorem z_nonzero : π p.dz (p.a-p.b) ≠ 0 := by
  intro h
  obtain ⟨t,ht⟩ := (π_zero _ _).mp h
  apply (p.proper (-t)).2.2
  change p.X t - p.Y t = p.a - p.b at ht
  rw [map_neg,map_neg,show p.a = p.X t - p.Y t + p.b from (sub_eq_iff_eq_add.mp ht.symm)]
  abel

variable [Finite F]

theorem factors : Nonempty (Factor p.dx p.Y) ∧ Nonempty (Factor p.dy p.X) ∧
    Nonempty (Factor p.dz p.Y) := by
  refine ⟨factor _ _ ?_ p.span,factor _ _ ?_ ?_,factor _ _ ?_ ?_⟩
  · intro t
    change p.Y (p.X t - t) = p.X (p.Y t) - p.Y t
    rw [map_sub,p.comm]
  · intro t
    change p.X (p.Y t - t) = p.Y (p.X t) - p.X t
    rw [map_sub,p.comm]
  · intro t
    obtain ⟨r,s,e⟩ := p.span t
    exact ⟨s,r,(add_comm _ _).trans e⟩
  · intro t
    change p.Y (p.X t - p.Y t) = p.X (p.Y t) - p.Y (p.Y t)
    rw [map_sub,p.comm]
  · intro t
    obtain ⟨r,s,rfl⟩ := p.span t
    refine ⟨r,r+s,?_⟩
    change p.X r - p.Y r + (p.Y (r+s) - (r+s)) =
      p.X r - r + (p.Y s - s)
    rw [map_add]
    abel

omit [Finite F] in
theorem joint (A : Factor p.dx p.Y) (B : Factor p.dy p.X) (C : Factor p.dz p.Y)
    (a : F ⧸ p.dx.range) (b : F ⧸ p.dy.range) (c : F ⧸ p.dz.range) :
    ∃ t, π p.dx t = a ∧ π p.dy t = b ∧ π p.dz t = c := by
  obtain ⟨x,hx⟩ := A.solve (-a)
  obtain ⟨x',hx'⟩ := A.solve x
  obtain ⟨r,rfl⟩ := onto p.dx x'
  obtain ⟨y,hy⟩ := B.solve b
  obtain ⟨y',hy'⟩ := B.solve y
  obtain ⟨s,rfl⟩ := onto p.dy y'
  obtain ⟨z,hz⟩ := C.solve c
  obtain ⟨z',hz'⟩ := C.solve z
  obtain ⟨u,rfl⟩ := onto p.dz z'
  refine ⟨p.dz (p.dy r) + p.dz (p.dx s) + p.dx (p.dy u),?_,?_,?_⟩
  · have hr : π p.dx (p.dy r) = x := by
      change π p.dx (p.Y r - r) = x
      rw [map_sub,A.lift]
      exact hx'
    change π p.dx (p.X (p.dy r) - p.Y (p.dy r) +
      (p.X (p.dx s) - p.Y (p.dx s)) + p.dx (p.dy u)) = a
    rw [map_add,π_apply,add_zero,map_add,map_sub,map_sub,p.x_id,p.x_id,A.lift,A.lift,
      π_apply,map_zero,sub_zero,add_zero,hr,← neg_sub,show A.V x - x = -a from hx,neg_neg]
  · have hs : π p.dy (p.dx s) = y := by
      change π p.dy (p.X s - s) = y
      rw [map_sub,B.lift]
      exact hy'
    change π p.dy (p.X (p.dy r) - p.Y (p.dy r) +
      (p.X (p.dx s) - p.Y (p.dx s)) + (p.X (p.dy u) - p.dy u)) = b
    simp only [map_add,map_sub,p.y_id,B.lift,π_apply,map_zero,sub_zero,zero_add,add_zero,hs]
    exact hy
  · have hu : π p.dz (p.dy u) = z := by
      change π p.dz (p.Y u - u) = z
      rw [map_sub,C.lift]
      exact hz'
    rw [map_add,map_add,π_apply,π_apply,add_zero,zero_add]
    change π p.dz (p.X (p.dy u) - p.dy u) = c
    rw [map_sub,p.z_id,C.lift,hu]
    exact hz

end Plane
end SchreierDipole.One
