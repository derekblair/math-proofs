import CubicOrigin
import Mathlib.Data.Fintype.Card

namespace OrderTwoSlit
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)
def difference (x : F) := T x - x

theorem gap_two_on_image (hc : ∀ z, cub T z = z) (x : F) :
    T (T x) - x = -(T (T (difference T x))) := by
  have h3 : T (T (T x)) = x := hc x
  simp only [difference,map_sub,h3]
  abel

theorem gap_two_unique_on_image (hc : ∀ z, cub T z = z)
    {x y : F} (h : T (T x) - x = T (T y) - y) :
    difference T x = difference T y := by
  rw [gap_two_on_image T hc, gap_two_on_image T hc] at h
  exact T.injective (T.injective (neg_injective h))

/-- Avoid a finite list of nonempty gap one/two collision events using
    more pairwise distinct initial linear displacements than events. -/
theorem avoid_gaps {n m : Nat} (hsize : n < m)
    (start : Fin m → F) (hinj : Function.Injective (fun i => difference T (start i)))
    (gap : Fin n → Bool) (target : Fin n → F)
    (hc : ∀ z, cub T z = z) :
    ∃ i, ∀ j, (if gap j then T (T (start i)) - start i else difference T (start i)) ≠ target j := by
  classical
  by_contra hh
  push_neg at hh
  choose which prop using hh
  have hwi : Function.Injective which := by
    intro i k eq
    have h := (prop i).trans (eq ▸ (prop k).symm)
    apply hinj
    cases hgap : gap (which i)
    · simpa only [hgap,if_false,Bool.false_eq_true] using h
    · exact gap_two_unique_on_image T hc (by simpa only [hgap,if_true] using h)
  exact (Nat.not_le_of_gt hsize) (by simpa using Fintype.card_le_of_injective which hwi)

#print axioms gap_two_unique_on_image
#print axioms avoid_gaps
end OrderTwoSlit
