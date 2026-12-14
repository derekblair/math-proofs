import MathProofs.SchreierDipole.FourSites

/-! All conjugates of the marked face generate the derived group. -/
namespace SchreierDipole.Rail

universe u
variable {G : Type u} [Group G] {x y : G}

theorem face_span (gen : Subgroup.closure ({x,y} : Set G) = ⊤) (K : Subgroup G)
    (h : ∀ g : G, (conjugate g (face x y) : G) ∈ K) : commutator G ≤ K := by
  let f := QuotientGroup.mk' K.normalCore
  have e : f (face x y) = 1 := (QuotientGroup.eq_one_iff _).mpr h
  have c : Commute (f x) (f y) := by
    change f (x⁻¹*y*x*y⁻¹) = 1 at e
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_inv_eq_one, mul_assoc,
      inv_mul_eq_iff_eq_mul] at e
    exact e.symm
  have extend (a : G ⧸ K.normalCore) (cx : Commute a (f x)) (cy : Commute a (f y))
      (g : G) : Commute a (f g) := by
    have mem : g ∈ Subgroup.closure ({x,y} : Set G) := by rw [gen]; exact Subgroup.mem_top _
    induction mem using Subgroup.closure_induction with
    | mem z hz =>
      rcases (show z = x ∨ z = y by simpa using hz) with rfl|rfl
      · exact cx
      · exact cy
    | one => rw [map_one]; exact Commute.one_right _
    | mul a b _ _ ha hb => rw [map_mul]; exact ha.mul_right hb
    | inv a _ ha => rw [map_inv]; exact ha.inv_right
  apply le_trans _ K.normalCore_le
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  have e := extend (f a) (extend _ (.refl _) c a).symm (extend _ c.symm (.refl _) a).symm b
  apply (QuotientGroup.eq_one_iff _).mp
  change f _ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr e

open scoped IsMulCommutative
variable {H : Subgroup G} [IsMulCommutative (commutator G)]

theorem nonzero (gen : Subgroup.closure ({x,y} : Set G) = ⊤) (ab : ¬commutator G ≤ H) :
    ∃ g, mark H x y g ≠ 0 := by
  by_contra! zero
  apply ab
  apply face_span gen H
  intro g
  have e : coord H 1 = coord H (conjugate g (face x y)) := (zero g).symm
  simpa using (coord_eq H _ _).mp e

theorem fixes (gen : Subgroup.closure ({x,y} : Set G) = ⊤) (T : AddAut (Fiber H))
    (h : ∀ g, T (mark H x y g) = mark H x y g) (a : Fiber H) : T a = a := by
  let K : Subgroup (commutator G) :=
    { carrier := {c | T (coord H c) = coord H c}
      one_mem' := map_zero T
      mul_mem' := by
        intro c d hc hd
        change T (coord H c + coord H d) = coord H c + coord H d
        rw [map_add]
        exact congrArg₂ (· + ·) hc hd
      inv_mem' := by
        intro c hc
        change T (-coord H c) = -coord H c
        rw [map_neg]
        exact congrArg Neg.neg hc }
  have le := face_span gen (K.map (commutator G).subtype) (fun g => ⟨_,h g,rfl⟩)
  obtain ⟨c,rfl⟩ := coord_surj H a
  obtain ⟨d,hd,eq⟩ := le c.property
  have : d = c := Subtype.ext eq
  exact this ▸ (show T (coord H d) = coord H d from hd)

def Rigid (s : Return H x y) : Prop :=
  (∀ t, s.T t = t) ∧ (∀ g, mark H x y (g*x⁻¹) = mark H x y g) ∧
  ∀ g, s.u g ≠ 0 ∧ (mark H x y g = 0 ∨ s.u g + mark H x y g = 0)

theorem rigid [Finite G] (s : Return H x y) (root : Reject.{u} [])
    (gen : Subgroup.closure ({x,y} : Set G) = ⊤) (four : Four (periods H x y))
    (odd : ¬2 ∣ Nat.card (commutator G)) (no : ¬Dyadic (Edge H x y)) : Rigid s := by
  have h := s.force root four odd no
  have inv (g : G) := (h g).2.1
  have ht (g : G) : s.T (mark H x y g) = mark H x y g := by rw [s.shift,inv,inv]
  exact ⟨fixes gen s.T ht,inv,fun g => ⟨(h g).1,(h g).2.2 (ht g)⟩⟩

end SchreierDipole.Rail
