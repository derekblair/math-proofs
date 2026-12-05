import CubicSmallActual
import CubicZeroNormActual
import Mathlib.Data.List.Nodup

namespace OrderTwoSlit.SmallCubicModels
variable {F : Type*} [AddCommGroup F]

theorem five_from_other (T : F ≃+ F) (x y : F)
    (hd : Function.Injective (fun z : F => z+z))
    (hj : difference T y ≠ 0)
    (hk : difference T x ≠ 0)
    (hkj : difference T x ≠ difference T y)
    (hknj : difference T x ≠ -difference T y) :
    ∃ start : Fin 5 → F, Function.Injective (fun i => difference T (start i)) := by
  let j := difference T y
  let k := difference T x
  change j ≠ 0 at hj
  change k ≠ 0 at hk
  change k ≠ j at hkj
  change k ≠ -j at hknj
  have nne (z : F) (hz : z≠0) : z ≠ -z := by
    intro h
    apply hz
    apply hd
    change z+z = 0+0
    calc
      _ = -z+z := congrArg (· + z) h
      _ = _ := by simp
  have hjj : j ≠ -j := nne j hj
  have hkk : k ≠ -k := nne k hk
  have hjnk : j ≠ -k := by
    intro h
    apply hknj
    rw [h, neg_neg]
  have hnjnk : -j ≠ -k := fun h => hkj (neg_injective h).symm
  let l : List F := [0,y,-y,x,-x]
  have lmap : l.map (difference T) = [0,j,-j,k,-k] := by
    have zero : difference T 0 = 0 := by simp [difference]
    simp [l,zero,shift_diff_neg,j,k]
  have ndup : List.Nodup (l.map (difference T)) := by
    rw [lmap]
    simp [List.nodup_cons, hj,hk, Ne.symm hj, Ne.symm hk, hjj, hkk,
      Ne.symm hkj, hjnk, Ne.symm hknj, hnjnk]
  refine ⟨fun i => l.get i,?_⟩
  intro i u e
  have hz : (l.map (difference T)).get i = (l.map (difference T)).get u := by
    simp only [List.get_eq_getElem,List.getElem_map] at e ⊢
    exact e
  exact ndup.get_inj_iff.mp hz

theorem zero_norm_any_image (T : F ≃+ F) (a b : F)
    (hd : Function.Injective (fun z : F => z+z))
    (hc : ∀ z, cub T z = z)
    (ha : ∀ z, difference T z ≠ a) (hb : ∀ z, difference T z ≠ b)
    (hNa : a+T a+T (T a)=0) (hNb : b+T b+T (T b)=0)
    (hne : difference T (b-a) ≠ 0) :
    HasCycle (affine T a) (affine T b) 8 ∨ HasCycle (affine T a) (affine T b) 32 := by
  classical
  by_cases hh : ∀ z, difference T z = 0 ∨ difference T z = difference T (b-a) ∨
      difference T z = -difference T (b-a)
  · exact small_image_actual T a b hd hc ha hb hNa hNb hne hh
  · push_neg at hh
    obtain ⟨x, hx0, hx1, hx2⟩ := hh
    obtain ⟨start,hstart⟩ := five_from_other T x (b-a) hd hne hx0 hx1 hx2
    have hneq : T (b-a) ≠ b-a := fun e => hne (sub_eq_zero.mpr e)
    have alt (z : F) (h : z+T z+T (T z)=0) : T (T z)= -(z+T z) :=
      eq_neg_of_add_eq_zero_left ((add_comm (T (T z)) (z+T z)).trans h)
    exact Or.inr (zero_norm_c32_five_image T a b hc (alt a hNa) (alt b hNb) ha hb hneq hd start hstart)

#print axioms five_from_other
#print axioms zero_norm_any_image
end OrderTwoSlit.SmallCubicModels
