import MathProofs.SchreierDipole.TwoRows

/-! In a counterexample the translations have just one magnitude,
and that element generates the additive fiber. -/
namespace SchreierDipole.Slit
open Affine Rail
open scoped IsMulCommutative

def Signed {F : Type*} [AddCommGroup F] (b a : F) := b = a ∨ b = -a

namespace Signed
variable {F : Type*} [AddCommGroup F] {a b c : F}

theorem trans (h : Signed c b) (k : Signed b a) : Signed c a := by
  rcases h with rfl|rfl
  · exact k
  · rcases k with rfl|rfl
    · exact .inr rfl
    · exact .inl (neg_neg _)

theorem symm (h : Signed a b) : Signed b a := by
  rcases h with rfl|rfl
  · exact .inl rfl
  · exact .inr (neg_neg _).symm

end Signed

universe u
variable {G : Type u} [Group G] [IsMulCommutative (commutator G)]
    {H : Subgroup G} {x y : G}

namespace Rows
variable (s : Rows H x y)

theorem preserve (g : G) : s.u (g*x) = s.u g := by
  have e := congrArg (move H x) (s.step g 0)
  rw [map_zero,zero_add,move_site H x y g x 0,s.step,move_site,map_zero,zero_add] at e
  exact site_inj _ _ _ _ e

theorem uniform (gen : Subgroup.closure ({x,y} : Set G) = ⊤)
    (link : ∀ g, Signed (s.u (g*y)) (s.u g)) (g r : G) : Signed (s.u r) (s.u g) := by
  have all (t : G) : ∀ z, Signed (s.u (z*t)) (s.u z) := by
    have mem : t ∈ Subgroup.closure ({x,y} : Set G) := by rw [gen]; exact Subgroup.mem_top _
    induction mem using Subgroup.closure_induction with
    | mem t ht =>
      rcases (show t = x ∨ t = y by simpa using ht) with rfl|rfl
      · exact fun z => .inl (s.preserve z)
      · exact link
    | one => exact fun z => .inl (by rw [mul_one])
    | mul a b _ _ ha hb =>
      intro z
      rw [← mul_assoc]
      exact (hb _).trans (ha _)
    | inv a _ ha =>
      intro z
      have h := ha (z*a⁻¹)
      rw [inv_mul_cancel_right] at h
      exact h.symm
  simpa using all (g⁻¹*r) g

theorem span (gen : Subgroup.closure ({x,y} : Set G) = ⊤) (g : G)
    (all : ∀ r, Signed (s.u r) (s.u g))
    (K : AddSubgroup (Fiber H)) (hk : s.u g ∈ K) (a : Fiber H) : a ∈ K := by
  have mem (r : G) : s.u r ∈ K := by
    rcases all r with h|h
    · exact h.symm ▸ hk
    · rw [h]; exact K.neg_mem hk
  let L : Subgroup (commutator G) :=
    { carrier := {c | coord H c ∈ K}
      one_mem' := K.zero_mem
      mul_mem' := fun a b => K.add_mem a b
      inv_mem' := fun a => K.neg_mem a }
  have le : commutator G ≤ L.map (commutator G).subtype := by
    apply face_span gen
    intro r
    refine ⟨conjugate r (face x y),?_,rfl⟩
    change mark H x y r ∈ K
    rw [← s.changed]
    exact K.sub_mem (mem _) (mem _)
  obtain ⟨c,rfl⟩ := coord_surj H a
  obtain ⟨d,hd,eq⟩ := le c.property
  have : d = c := Subtype.ext eq
  exact this ▸ (show coord H d ∈ K from hd)

end Rows

variable {F : Type*} [AddCommGroup F]

def three (a : F) (h : a+a+a = 0) : AddSubgroup F where
  carrier := {b | b = 0 ∨ Signed b a}
  zero_mem' := .inl rfl
  neg_mem' := by
    rintro b (rfl|rfl|rfl)
    · exact .inl neg_zero
    · exact .inr (.inr rfl)
    · exact .inr (.inl (neg_neg _))
  add_mem' := by
    have e := eq_neg_of_add_eq_zero_left h
    rintro b c (rfl|rfl|rfl) (rfl|rfl|rfl) <;> simp [Signed,e,← neg_add]

theorem dichotomy (a : F) (span : ∀ K : AddSubgroup F, a ∈ K → ∀ t, t ∈ K)
    (V : AddAut F) (h : Signed (V a) a) :
    (∀ t, V t = t) ∨ (∀ t, V t = -t) := by
  let I := AddMonoidHom.id F
  rcases h with h|h
  · left
    have mem : a ∈ (V.toAddMonoidHom - I).ker := sub_eq_zero.mpr h
    exact fun t => sub_eq_zero.mp (span _ mem t)
  · right
    have mem : a ∈ (V.toAddMonoidHom + I).ker := eq_neg_iff_add_eq_zero.mp h
    exact fun t => eq_neg_of_add_eq_zero_left (span _ mem t)

end SchreierDipole.Slit
