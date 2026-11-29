import FullSlits
import NegSlit
import Mathlib.Data.Fintype.Card

namespace NineAdapter.TwoCommuting
open OrderTwoRecover OrderTwoFullSlits SignedSlitRows
variable {G : Type} [AddCommGroup G]

/-- Reversible map for an actual affine matching, with both directions. -/
def affineRev (T : G ≃+ G) (a : G) : Rev G where
  run x := T x+a
  rev x := T.symm (x-a)
  left x := by simp
  right x := by simp

def law : AffineLaw G where
  zero := 0
  add := (· + ·)
  zeroLeft := zero_add
  assoc := add_assoc
  comm := add_comm
  cancel := add_right_cancel

abbrev marked (T : G ≃+ G) (a b : G) := rowMark (affineRev T a) (affineRev T b)
abbrev switch (U : G ≃+ G) (v : G) := switchMark (affineRev U v)

abbrev FullEdge (T U : G ≃+ G) (a b v : G) :=
  EdgeFull (affineRev T a) (affineRev T b) (affineRev U v)

theorem proper_of_outside (T : G ≃+ G) {a : G} (ha : a ∉ image T) :
    ∀ x, (affineRev T a).run x ≠ x := by
  intro x eq
  apply ha
  use -x
  change T (-x) - (-x) = a
  rw [map_neg]
  change T x + a = x at eq
  have h := congrArg (fun z : G => z-T x) eq
  calc
    -T x - -x = x-T x := by abel
    _ = T x + a - T x := h.symm
    _ = a := by abel

theorem commute_of_displacement (T : G ≃+ G) (a b : G)
    (h : displacement T a = displacement T b) (x : G) :
    (affineRev T b).run ((affineRev T a).run x) =
      (affineRev T a).run ((affineRev T b).run x) := by
  change T a-a = T b-b at h
  change T (T x+a)+b = T (T x+b)+a
  rw [map_add,map_add]
  calc
    T (T x)+T a+b = T (T x)+(T a-a)+(a+b) := by abel
    _ = T (T x)+(T b-b)+(a+b) := by rw [h]
    _ = T (T x)+T b+a := by abel

def otherTranslation (T U : G ≃+ G) (b v : G) : G := U b + v - T v

theorem otherAffine (T U : G ≃+ G) (b v : G)
    (TU : ∀ x, T (U x)=U (T x)) (x : G) :
    (conj (affineRev T b) (affineRev U v)).run x =
      (affineRev T (otherTranslation T U b v)).run x := by
  change U (T (U.symm (x-v))+b)+v = T x+(U b+v-T v)
  rw [map_add,← TU,U.apply_symm_apply,map_sub]
  abel

theorem commute_other_of_displacement (T U : G ≃+ G) (a b v : G)
    (TU : ∀ x, T (U x)=U (T x))
    (h : displacement T a = displacement T (otherTranslation T U b v)) (x : G) :
    (conj (affineRev T b) (affineRev U v)).run ((affineRev T a).run x) =
      (affineRev T a).run ((conj (affineRev T b) (affineRev U v)).run x) := by
  rw [otherAffine T U b v TU, otherAffine T U b v TU]
  exact commute_of_displacement T a (otherTranslation T U b v) h x

/-- The two commuting exceptional comparisons imply a short dyadic cycle
in the *two-bridge* affine graph under derived transitivity and nontrivial
displacement. This is intentionally not a one-slit statement. -/
theorem bothCommutingFull (T U : G ≃+ G) (a b v : G)
    (TU : ∀ x, T (U x)=U (T x))
    (ha : a ∉ image T) (hb : b ∉ image T)
    (equal1 : displacement T a = displacement T b)
    (equal2 : displacement T a = displacement T (otherTranslation T U b v))
    (nontriv : ∃ z, T z ≠ z)
    (derived : ∀ x y, Transports (marked T a b) (switch U v) (false,x) (false,y)) :
    ∃ n, (n=4 ∨ n=8 ∨ n=16) ∧ OrderTwoSlit.CycleIn (FullEdge T U a b v) n := by
  classical
  by_cases c4 : OrderTwoSlit.CycleIn (FullEdge T U a b v) 4
  · exact ⟨4,Or.inl rfl,c4⟩
  by_cases c8 : OrderTwoSlit.CycleIn (FullEdge T U a b v) 8
  · exact ⟨8,Or.inr (Or.inl rfl),c8⟩
  by_cases c16 : OrderTwoSlit.CycleIn (FullEdge T U a b v) 16
  · exact ⟨16,Or.inr (Or.inr rfl),c16⟩
  obtain ⟨z,hz⟩ := nontriv
  refine (hz (linear_trivial_of_commuting_slits law (fun x y => inferInstance)
    (affineRev T a) (affineRev T b) (affineRev U v)
    T U a b v ⟨T.map_zero,T.map_add⟩ ⟨U.map_zero,U.map_add⟩ TU
    (fun h => U.injective h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (proper_of_outside T ha) (proper_of_outside T hb)
    (commute_of_displacement T a b equal1)
    (commute_other_of_displacement T U a b v TU equal2)
    c4 c8 c16 derived z)).elim

theorem nontriv_of_image_large (T : G ≃+ G) (large : 2 ≤ Nat.card (image T)) :
    ∃ z, T z ≠ z := by
  classical
  letI : Finite (image T) := Nat.finite_of_card_ne_zero (by omega)
  letI : Nontrivial (image T) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z,hz⟩ := exists_ne (0 : image T)
  obtain ⟨x,hx⟩ := z.property
  use x
  intro e
  apply hz
  apply Subtype.ext
  change displacement T x = (z:G) at hx
  rwa [displacement,e,sub_self,eq_comm] at hx

/-- The actual size-nine instance of the two-commuting full-graph result. -/
theorem bothCommutingNine (T U : G ≃+ G) (a b v : G)
    (TU : ∀ x, T (U x)=U (T x))
    (ha : a ∉ image T) (hb : b ∉ image T)
    (equal1 : displacement T a = displacement T b)
    (equal2 : displacement T a = displacement T (otherTranslation T U b v))
    (nine : Nat.card (image T) = 9)
    (derived : ∀ x y, Transports (marked T a b) (switch U v) (false,x) (false,y)) :
    ∃ n, (n=4 ∨ n=8 ∨ n=16) ∧ OrderTwoSlit.CycleIn (FullEdge T U a b v) n :=
  bothCommutingFull T U a b v TU ha hb equal1 equal2
    (nontriv_of_image_large T (by omega)) derived

#print axioms bothCommutingNine
end NineAdapter.TwoCommuting
