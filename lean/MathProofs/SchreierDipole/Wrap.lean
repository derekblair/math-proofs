import MathProofs.SchreierDipole.Fixed
import MathProofs.SchreierDipole.Strip

/-! The common linear part of a wrapped edge comes from a representative
in H. Conjugating by this element respects H ∩ G′ even for nonnormal H. -/
namespace SchreierDipole.Affine

variable {G : Type*} [Group G] (H : Subgroup G) (x y : G)
open scoped IsMulCommutative

def conj (h : H) (a : commutator G) : commutator G :=
  ⟨(h : G)⁻¹ * a * h, by
    apply (show ∀ g : G, Abelianization.of g = 1 → g ∈ commutator G by
      intro g;rw [← Abelianization.ker_of,MonoidHom.mem_ker];exact id)
    simp [of_derived]⟩

variable [IsMulCommutative (commutator G)]

def action (h : H) (u : Fiber H) : Fiber H :=
  Quotient.lift (fun a => coord H (conj H h a)) (by
    intro a b he
    apply (coord_eq H _ _).mpr
    have t := (coord_eq H a b).mp (Quotient.sound he)
    change (h : G)⁻¹ * b * h * ((h : G)⁻¹ * a * h)⁻¹ ∈ H
    rw [show (h : G)⁻¹ * b * h * ((h : G)⁻¹ * a * h)⁻¹ =
      (h : G)⁻¹ * (b * (a : G)⁻¹) * h by group]
    exact H.mul_mem (H.mul_mem (H.inv_mem h.property) t) h.property) u.toMul

theorem undo (h : H) (u : Fiber H) : action H h⁻¹ (action H h u) = u := by
  obtain ⟨a,rfl⟩ := coord_surj H u
  change coord H (conj H h⁻¹ (conj H h a)) = coord H a
  congr 1
  ext
  simp [conj,mul_assoc]

def linear (h : H) : AddAut (Fiber H) where
  toFun := action H h
  invFun := action H h⁻¹
  left_inv := undo H h
  right_inv a := by simpa using undo H h⁻¹ a
  map_add' a b := by
    obtain ⟨a,rfl⟩ := coord_surj H a
    obtain ⟨b,rfl⟩ := coord_surj H b
    change coord H (conj H h (a*b)) = coord H (conj H h a * conj H h b)
    congr 1
    ext
    simp [conj,mul_assoc]

theorem wrap (h : H) {p q : Site}
    (rel : Abelianization.of (h : G) = marked x y (p + (0,1) - q)) :
    ∃ c : Fiber H, ∀ a, move H y (sheet H x y p a) =
      sheet H x y q (linear H h a + c) := by
  let t : commutator G := ⟨(h : G)⁻¹ * rep x y p * y * (rep x y q)⁻¹, by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    simp only [map_mul,map_inv,rep_marked,rel,marked_sub]
    rw [show marked x y (p + (0,1)) = marked x y p * Abelianization.of y by
      simp [marked,zpow_add,mul_comm,mul_left_comm]]
    group⟩
  refine ⟨coord H t, fun a => ?_⟩
  obtain ⟨b,rfl⟩ := coord_surj H a
  change coset H (b * rep x y p * y) = coset H (((conj H h b * t : commutator G) : G) * rep x y q)
  apply (coset_eq H _ _).mpr
  change (h : G)⁻¹ * b * h * ((h : G)⁻¹ * rep x y p * y * (rep x y q)⁻¹) *
    rep x y q * ((b : G) * rep x y p * y)⁻¹ ∈ H
  convert H.inv_mem h.property using 1
  group

omit [IsMulCommutative (commutator G)] in
theorem representative {p : Site} (mem : p ∈ periods H x y) :
    ∃ h : H, Abelianization.of (h : G) = marked x y p := by
  obtain ⟨g,h,e⟩ := mem
  exact ⟨⟨g,h⟩,e⟩

variable {F : Type*} [AddCommGroup F]

def values (T : AddAut F) (c : ℕ → F) : Values F where
  T := T
  f i := ((i/8) • T) (((12 : ℕ) • T).symm (c (i%8)))
  step i := by
    rw [Nat.add_comm 8 i, Nat.add_div_right _ (by decide), Nat.add_mod_right, succ_nsmul']
    rfl

theorem offset_values (T : AddAut F) (c : ℕ → F) (i : ℕ) (hi : i < 8) :
    offset (values T c) i = c i := by
  unfold offset values
  simp only [show (96+i)/8 = 12 by omega,show (96+i)%8 = i by omega,
    AddEquiv.apply_symm_apply]

end SchreierDipole.Affine
