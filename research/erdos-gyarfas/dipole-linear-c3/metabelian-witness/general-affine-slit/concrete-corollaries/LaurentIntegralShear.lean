import LaurentUnipotent

namespace OrderTwoSlit.General

def integralShear : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (p.1+p.2,p.2)
  invFun p := (p.1-p.2,p.2)
  left_inv p := by ext <;> simp <;> omega
  right_inv p := by ext <;> simp <;> omega
  map_add' p q := by ext <;> simp <;> abel

theorem shear_difference (p : ℤ × ℤ) : difference integralShear p=(p.2,0) := by
  ext <;> simp [difference,integralShear]

theorem shear_range (p : ℤ × ℤ) : p ∈ (differenceHom integralShear).range ↔ p.2=0 := by
  constructor
  · rintro ⟨v,hv⟩
    change difference integralShear v=p at hv
    rw [shear_difference] at hv
    exact (congrArg Prod.snd hv).symm
  · intro h
    refine ⟨(0,p.1),?_⟩
    change difference integralShear (0,p.1)=p
    rw [shear_difference]
    exact Prod.ext rfl h.symm

theorem shear_quotient_no_two :
    Function.Injective (fun z : (ℤ × ℤ) ⧸ (differenceHom integralShear).range => z+z) := by
  let J := (differenceHom integralShear).range
  let P := qdiff integralShear
  intro x y e
  have rep (z : (ℤ × ℤ) ⧸ J) : ∃ p, P p=z := QuotientAddGroup.mk_surjective z
  obtain ⟨a,rfl⟩ := rep x
  obtain ⟨b,rfl⟩ := rep y
  change P a+P a=P b+P b at e
  have h : P ((a-b)+(a-b))=0 := by
    simp only [map_add,map_sub]
    rw [show P a-P b+(P a-P b)=(P a+P a)-(P b+P b) by abel,e,sub_self]
  have m : ((a-b)+(a-b))∈J := (QuotientAddGroup.eq_zero_iff _).mp h
  have e2 := (shear_range _).mp m
  change (a.2-b.2)+(a.2-b.2)=0 at e2
  have m1 : a-b ∈ J := (shear_range _).mpr (show a.2-b.2=0 by omega)
  exact sub_eq_zero.mp (by simpa only [map_sub] using (QuotientAddGroup.eq_zero_iff _).mpr m1)

theorem integral_shear_dyadic (a b : ℤ × ℤ) (ha : a.2≠0) (hb : b.2≠0)
    (hd : a.2≠b.2) :
    HasCycle (affine integralShear a) (affine integralShear b) 4 ∨
    HasCycle (affine integralShear a) (affine integralShear b) 8 ∨
    HasCycle (affine integralShear a) (affine integralShear b) 16 ∨
    HasCycle (affine integralShear a) (affine integralShear b) 32 := by
  have nil (p : ℤ × ℤ) : ((differenceHom integralShear : ℤ × ℤ → ℤ × ℤ)^[2]) p=0 := by
    change difference integralShear (difference integralShear p)=0
    rw [shear_difference,shear_difference]
    rfl
  have fi : Function.Injective (fun p : ℤ × ℤ => p+p) := by
    intro p q h
    have h1 : p.1+p.1=q.1+q.1 := congrArg Prod.fst h
    have h2 : p.2+p.2=q.2+q.2 := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)
  have proper (p : ℤ × ℤ) (h : p.2≠0) (x : ℤ × ℤ) : difference integralShear x≠p := by
    intro he
    rw [shear_difference] at he
    exact h (congrArg Prod.snd he).symm
  have move : integralShear (b-a)≠b-a := by
    intro eq
    have e := congrArg Prod.fst eq
    change (b.1-a.1)+(b.2-a.2)=b.1-a.1 at e
    exact hd (by omega)
  exact affine_slit_dyadic_of_unipotent integralShear a b 2 nil fi shear_quotient_no_two
    (proper a ha) (proper b hb) move


theorem integral_shear_c8_or_c32 (a b : ℤ × ℤ) (ha : a.2≠0) (hb : b.2≠0)
    (hd : a.2≠b.2) :
    HasCycle (affine integralShear a) (affine integralShear b) 8 ∨
    HasCycle (affine integralShear a) (affine integralShear b) 32 := by
  have anti : antiFree integralShear := by
    intro p q h
    have h1 : (p.1+p.2)+p.1=(q.1+q.2)+q.1 := congrArg Prod.fst h
    have h2 : p.2+p.2=q.2+q.2 := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)
  have fi : Function.Injective (fun p : ℤ × ℤ => p+p) := by
    intro p q h
    have h1 : p.1+p.1=q.1+q.1 := congrArg Prod.fst h
    have h2 : p.2+p.2=q.2+q.2 := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)
  have proper (p : ℤ × ℤ) (h : p.2≠0) (x : ℤ × ℤ) : difference integralShear x≠p := by
    intro he
    rw [shear_difference] at he
    exact h (congrArg Prod.snd he).symm
  have move : integralShear (b-a)≠b-a := by
    intro eq
    have e := congrArg Prod.fst eq
    change (b.1-a.1)+(b.2-a.2)=b.1-a.1 at e
    exact hd (by omega)
  have plus : integralShear (integralShear (b-a))≠ -(b-a) := by
    intro eq
    have e := congrArg Prod.snd eq
    change b.2-a.2= -(b.2-a.2) at e
    exact hd (by omega)
  have nc : ¬ ∀ z, cub integralShear z=z := by
    intro e
    have h : (3 : ℤ)=0 := congrArg Prod.fst (e (0,1))
    omega
  exact dyadic_not_cubic integralShear a b anti (proper a ha) (proper b hb)
    move plus fi shear_quotient_no_two nc

#print axioms integral_shear_dyadic
#print axioms integral_shear_c8_or_c32
end OrderTwoSlit.General
