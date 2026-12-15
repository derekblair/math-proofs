import Mathlib.Tactic.Abel
import CoordinateBridge

namespace NineAbelian
open ImageNine

variable {F : Type*} [AddCommGroup F]

/-- The displacement subgroup homomorphism of the common affine linear part. -/
def displacement (T : F ≃+ F) : F →+ F := T.toAddMonoidHom - AddMonoidHom.id F

theorem displacement_apply (T : F ≃+ F) (x : F) :
    displacement T x = T x - x := rfl

abbrev DisplacementImage (T : F ≃+ F) : AddSubgroup F := (displacement T).range

def inImage (T : F ≃+ F) (x : F) : DisplacementImage T :=
  ⟨displacement T x, ⟨x,rfl⟩⟩

theorem inImage_surjective (T : F ≃+ F) : Function.Surjective (inImage T) := by
  intro z
  obtain ⟨x,hx⟩ := z.property
  exact ⟨x,Subtype.ext hx⟩

private theorem image_forward (T : F ≃+ F) (z : DisplacementImage T) :
    T (z : F) ∈ DisplacementImage T := by
  obtain ⟨x,hx⟩ := z.property
  use T x
  rw [← hx]
  simp only [displacement_apply, map_sub]

private theorem image_backward (T : F ≃+ F) (z : DisplacementImage T) :
    T.symm (z : F) ∈ DisplacementImage T := by
  obtain ⟨x,hx⟩ := z.property
  use T.symm x
  rw [← hx]
  simp only [displacement_apply, map_sub, AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]

/-- The restriction to (T−I)F of an ambient affine linear part. -/
def restrictImage (T : F ≃+ F) : DisplacementImage T ≃+ DisplacementImage T where
  toFun x := ⟨T x, image_forward T x⟩
  invFun x := ⟨T.symm x, image_backward T x⟩
  left_inv x := Subtype.ext (T.symm_apply_apply x)
  right_inv x := Subtype.ext (T.apply_symm_apply x)
  map_add' x y := Subtype.ext (T.map_add x y)

theorem restrictImage_inImage (T : F ≃+ F) (z : F) :
    restrictImage T (inImage T z) = inImage T (T z) := by
  apply Subtype.ext
  change T (displacement T z) = displacement T (T z)
  simp only [displacement_apply, map_sub]

/-- The excluded minus-identity restriction forces T²=I on the ambient fiber. -/
theorem square_of_restriction_neg (T : F ≃+ F)
    (h : ∀ z : DisplacementImage T, restrictImage T z = -z) (z : F) :
    T (T z) = z := by
  have hh := congrArg Subtype.val (h (inImage T z))
  change T (T z-z) = -(T z-z) at hh
  rw [map_sub] at hh
  calc
    T (T z) = T (T z)-T z+T z := by abel
    _ = -(T z-z)+T z := by rw [hh]
    _ = z := by abel

/-- The excluded diagonal ordered pair is exactly the commuting affine branch. -/
theorem affine_commute_iff (T : F ≃+ F) (a b : F) :
    Function.Commute (fun z => T z+a) (fun z => T z+b) ↔
      displacement T a = displacement T b := by
  constructor
  · intro h
    have e : T b+a = T a+b := by simpa using h 0
    rw [displacement_apply,displacement_apply]
    calc
      T a-a = (T a+b)-(a+b) := by abel
      _ = (T b+a)-(a+b) := by rw [e]
      _ = T b-b := by abel
  · intro h
    change T a-a = T b-b at h
    intro z
    change T (T z+b)+a = T (T z+a)+b
    rw [map_add,map_add]
    calc
      T (T z)+T b+a = T (T z)+(T b-b)+(a+b) := by abel
      _ = T (T z)+(T a-a)+(a+b) := by rw [h]
      _ = T (T z)+T a+b := by abel

/-- The actual common-linear image-nine setting yields one of the 150
atlas profiles, apart from the two separately proved exceptional cases. -/
theorem normalize_displacement_nine (T : F ≃+ F)
    (hc : Nat.card (DisplacementImage T) = 9)
    (hn : ∃ z : DisplacementImage T, restrictImage T z ≠ -z)
    (a b : F) (hab : displacement T a ≠ displacement T b) :
    ∃ (C : AtlasEncoding (DisplacementImage T)) (n x y c d : Nat),
      (n,x,y) ∈ allReps C.kind ∧ Inv C.kind c ∧ Inv C.kind d ∧
      (∀ u : DisplacementImage T,
         atPoint C.kind c (C.code (restrictImage T u)).val =
         atPoint C.kind n (atPoint C.kind c (C.code u).val)) ∧
      Conjugates C.kind d n n ∧
      atPoint C.kind d (atPoint C.kind c (C.code (inImage T a)).val) = x ∧
      atPoint C.kind d (atPoint C.kind c (C.code (inImage T b)).val) = y :=
  normalize_card_nine hc (restrictImage T) hn (inImage T a) (inImage T b)
    (fun h => hab (congrArg Subtype.val h))

#print axioms inImage_surjective
#print axioms restrictImage_inImage
#print axioms square_of_restriction_neg
#print axioms affine_commute_iff
#print axioms normalize_displacement_nine
end NineAbelian
