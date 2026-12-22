import BridgeFinal
import LaurentFinal

namespace OrderTwoFullSlits
open OrderTwoRecover OrderTwoSlit

variable {F : Type} [AddCommGroup F]

abbrev FullDyadic (A B V : Rev F) := FullCycle A B V 4 ∨ FullCycle A B V 8 ∨
  FullCycle A B V 16 ∨ FullCycle A B V 32

private theorem from_first {A B V : Rev F}
    (h : HasCycle A B 4 ∨ HasCycle A B 8 ∨ HasCycle A B 16 ∨ HasCycle A B 32) :
    FullDyadic A B V := by
  rcases h with h|h|h|h
  · exact Or.inl (first_inclusion h)
  · exact Or.inr (Or.inl (first_inclusion h))
  · exact Or.inr (Or.inr (Or.inl (first_inclusion h)))
  · exact Or.inr (Or.inr (Or.inr (first_inclusion h)))

private theorem from_second {A B V : Rev F}
    (h : HasCycle A.inv (conj B V).inv 4 ∨ HasCycle A.inv (conj B V).inv 8 ∨
         HasCycle A.inv (conj B V).inv 16 ∨ HasCycle A.inv (conj B V).inv 32) :
    FullDyadic A B V := by
  rcases h with h|h|h|h
  · exact Or.inl (second_inclusion h)
  · exact Or.inr (Or.inl (second_inclusion h))
  · exact Or.inr (Or.inr (Or.inl (second_inclusion h)))
  · exact Or.inr (Or.inr (Or.inr (second_inclusion h)))

theorem same_affine_commute_iff (T : F ≃+ F) (a b : F) :
    (∀ x, (affine T b).run ((affine T a).run x)=(affine T a).run ((affine T b).run x)) ↔
      T (b-a)=b-a := by
  constructor
  · intro h
    have he : T a+b=T b+a := by simpa [affine,map_add] using h 0
    apply sub_eq_zero.mp
    calc
      T (b-a)-(b-a) = (T b+a)-(T a+b) := by simp only [map_sub]; abel
      _ = 0 := sub_eq_zero.mpr he.symm
  · intro h x
    apply sub_eq_zero.mp
    change T (T x+a)+b-(T (T x+b)+a)=0
    calc
      _ = (b-a)-T (b-a) := by simp only [map_add,map_sub]; abel
      _ = 0 := sub_eq_zero.mpr h.symm

theorem affine_conjugate (T U : F ≃+ F) (bc : ∀ x,U (T x)=T (U x))
    (b v : F) : conj (affine T b) (affine U v) = affine T (U b+v-T v) := by
  apply OrderTwoPointwise.rev_ext
  intro x
  change U (T (U.symm (x-v))+b)+v = T x+(U b+v-T v)
  simp only [map_add,bc,U.apply_symm_apply,map_sub]
  abel

theorem no_affine_fixed_is_proper (T : F ≃+ F) (a : F)
    (h : ∀ x,(affine T a).run x≠x) : ∀ x, difference T x≠a := by
  intro x e
  apply h (-x)
  change T (-x)+a= -x
  change T x-x=a at e
  rw [map_neg,← e]; abel

theorem inverse_same_displacement_range (T : F ≃+ F) :
    (differenceHom T.symm).range = (differenceHom T).range := by
  ext x
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨-T.symm y,?_⟩
    change T (-(T.symm y))-(-(T.symm y))=x
    change T.symm y-y=x at hy
    simpa only [map_neg,T.apply_symm_apply,sub_neg_eq_add,add_comm,sub_eq_add_neg,neg_neg] using hy
  · rintro ⟨y,hy⟩
    refine ⟨-T y,?_⟩
    change T.symm (-(T y))-(-(T y))=x
    change T y-y=x at hy
    simpa only [map_neg,T.symm_apply_apply,sub_neg_eq_add,add_comm,sub_eq_add_neg,neg_neg] using hy

theorem inverse_anti_one (T : F ≃+ F) (h : General.antiFree T) :
    General.antiFree T.symm := by
  intro x y e
  have he := congrArg T e
  simp only [map_add,T.apply_symm_apply] at he
  apply h
  exact (add_comm _ _).trans (he.trans (add_comm _ _))

theorem inverse_anti_two (T : F ≃+ F) (h : Function.Injective (fun x : F => T (T x)+x)) :
    Function.Injective (fun x : F => T.symm (T.symm x)+x) := by
  intro x y e
  have he := congrArg (fun z : F => T (T z)) e
  change T (T (T.symm (T.symm x)+x))=T (T (T.symm (T.symm y)+y)) at he
  simp only [map_add,T.apply_symm_apply] at he
  apply h
  exact (add_comm _ _).trans (he.trans (add_comm _ _))

theorem anti_two_excludes (T : F ≃+ F) (h : Function.Injective (fun x : F => T (T x)+x))
    {d : F} (ne : T d≠d) : T (T d)≠ -d := by
  intro e
  have eq : T (T d)+d=T (T 0)+0 := by simp only [e,map_zero,neg_add_cancel,add_zero]
  exact ne (by rw [h eq,map_zero])

theorem inverse_displacement_nonfixed (T : F ≃+ F) (a c : F) (h : T (c-a)≠c-a) :
    T.symm ((-T.symm c)-(-T.symm a))≠(-T.symm c)-(-T.symm a) := by
  intro e
  let d := (-T.symm c)-(-T.symm a)
  have h1 : d=T d := by
    have ee := congrArg T e
    simpa only [T.apply_symm_apply] using ee
  have hd : T d= -(c-a) := by simp only [d,map_sub,map_neg,T.apply_symm_apply]; abel
  have h2 : -(c-a)= -(T (c-a)) := by
    have e2 := congrArg T h1
    rw [hd] at e2
    simpa only [map_neg] using e2
  exact h (neg_injective h2.symm)

theorem full_affine_dyadic
    (T U : F ≃+ F) (commTU : ∀ x,U (T x)=T (U x)) (a b v : F)
    (pa : ∀ x,difference T x≠a) (pb : ∀ x,difference T x≠b)
    (halfF : Function.Injective (fun x : F => x+x))
    (halfQ : Function.Injective (fun x : F ⧸ (differenceHom T).range => x+x))
    (anti1 : General.antiFree T)
    (anti2 : Function.Injective (fun x : F => T (T x)+x)) :
    FullDyadic (affine T a) (affine T b) (affine U v) := by
  classical
  let A := affine T a
  let B := affine T b
  let V := affine U v
  let c := U b+v-T v
  have conjC : conj B V=affine T c := affine_conjugate T U commTU b v
  have fA := General.affine_neq_fixed T a pa
  have fB := General.affine_neq_fixed T b pb
  by_cases hc : T (b-a)=b-a
  · by_cases hc2 : T (c-a)=c-a
    · have hA := (same_affine_commute_iff T a b).mpr hc
      have hC : ∀ x,(conj B V).run (A.run x)=A.run ((conj B V).run x) := by
        rw [conjC]
        exact (same_affine_commute_iff T a c).mpr hc2
      rcases full_double_commuting_dyadic A B V 0 fA fB hA hC with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · have ia : A.inv=affine T.symm (-T.symm a) := (affine_inverse T a).symm
      have ic : (conj B V).inv=affine T.symm (-T.symm c) := by rw [conjC,affine_inverse]
      have fa' : ∀ x,(affine T.symm (-T.symm a)).run x≠x := by
        rw [← ia]
        exact inverse_fixed_free fA
      have fc' : ∀ x,(affine T.symm (-T.symm c)).run x≠x := by
        rw [← ic]
        exact inverse_fixed_free (conj_fixed_free (V:=V) fB)
      have q' : Function.Injective (fun x : F ⧸ (differenceHom T.symm).range => x+x) := by
        rw [inverse_same_displacement_range]
        exact halfQ
      have move := inverse_displacement_nonfixed T a c hc2
      have cyc := General.affine_slit_dyadic T.symm (-T.symm a) (-T.symm c)
        (inverse_anti_one T anti1)
        (no_affine_fixed_is_proper T.symm _ fa') (no_affine_fixed_is_proper T.symm _ fc')
        move (anti_two_excludes T.symm (inverse_anti_two T anti2) move) halfF q'
      exact from_second (A:=A) (B:=B) (V:=V) (by rw [ia,ic]; exact cyc)
  · exact from_first (General.affine_slit_dyadic T a b anti1 pa pb hc (anti_two_excludes T anti2 hc) halfF halfQ)

#print axioms full_affine_dyadic
end OrderTwoFullSlits
