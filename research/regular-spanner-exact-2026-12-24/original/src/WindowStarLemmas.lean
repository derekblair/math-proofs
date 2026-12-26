import CyclicAllocationOn
open Finset Classical
namespace ShapeReduction
def wingLift {d p:ℕ} (A:(Fin d⊕Fin d)→(Fin d⊕Fin d)→Prop)
 (B:(Fin d⊕Fin d)→Fin p→Prop) (C:Fin p→Fin p→Prop) :
 (Fin d⊕Fin d⊕Fin p)→(Fin d⊕Fin d⊕Fin p)→Prop
 | .inl x,.inl y=>A (.inl x) (.inl y)
 | .inl x,.inr (.inl y)=>A (.inl x) (.inr y)
 | .inr (.inl x),.inl y=>A (.inr x) (.inl y)
 | .inr (.inl x),.inr (.inl y)=>A (.inr x) (.inr y)
 | .inl x,.inr (.inr y)=>B (.inl x) y
 | .inr (.inl x),.inr (.inr y)=>B (.inr x) y
 | .inr (.inr y),.inl x=>B (.inl x) y
 | .inr (.inr y),.inr (.inl x)=>B (.inr x) y
 | .inr (.inr x),.inr (.inr y)=>C x y
theorem wingLift_left_degree {d p:ℕ} (A:(Fin d⊕Fin d)→(Fin d⊕Fin d)→Prop)
 (B:(Fin d⊕Fin d)→Fin p→Prop) (C:Fin p→Fin p→Prop) (x:Fin d):
 (univ.filter (wingLift A B C (.inl x))).card=(univ.filter (A (.inl x))).card+(univ.filter (B (.inl x))).card := by
  classical
  rw [filter_sum_card,filter_sum_card,filter_sum_card (P:=A (.inl x))]
  simp only [wingLift,add_assoc]
  congr 2
theorem wingLift_right_degree {d p:ℕ} (A:(Fin d⊕Fin d)→(Fin d⊕Fin d)→Prop)
 (B:(Fin d⊕Fin d)→Fin p→Prop) (C:Fin p→Fin p→Prop) (x:Fin d):
 (univ.filter (wingLift A B C (.inr (.inl x)))).card=(univ.filter (A (.inr x))).card+(univ.filter (B (.inr x))).card := by
  classical
  rw [filter_sum_card,filter_sum_card,filter_sum_card (P:=A (.inr x))]
  simp only [wingLift,add_assoc]
  congr 2
theorem wingLift_common_degree {d p:ℕ} (A:(Fin d⊕Fin d)→(Fin d⊕Fin d)→Prop)
 (B:(Fin d⊕Fin d)→Fin p→Prop) (C:Fin p→Fin p→Prop) (x:Fin p):
 (univ.filter (wingLift A B C (.inr (.inr x)))).card=(univ.filter (fun y=>B y x)).card+(univ.filter (C x)).card := by
  classical
  rw [filter_sum_card,filter_sum_card,filter_sum_card (P:=fun y=>B y x)]
  simp only [wingLift,add_assoc]
  congr 2
def wingForbiddenBase {d:ℕ} (R X:Finset (Fin d)) : (Fin d⊕Fin d)→(Fin d⊕Fin d)→Prop
 | .inl x,.inr y=>¬(x∈R∧y∈X)
 | .inr y,.inl x=>¬(x∈R∧y∈X)
 | _,_=>False
def wingShort {d:ℕ} (R X:Finset (Fin d)) : (Fin d⊕Fin d)→ℕ
 | .inl x=>if x∈R then X.card else 0
 | .inr y=>if y∈X then R.card else 0
theorem wingBaseDegree {d:ℕ} (R X:Finset (Fin d)) (x:Fin d⊕Fin d):
 (univ.filter (wingForbiddenBase R X x)).card=d-wingShort R X x := by
  classical
  rw [filter_sum_card]
  rcases x with x|x
  · by_cases hx:x∈R
    · have hh:(univ.filter (fun y:Fin d=>y∉X))=univ\X:=by ext y; simp
      simp only [wingForbiddenBase,hx,true_and,wingShort,ite_true]
      rw [hh,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      simp
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact ((@mem_filter (Fin d) (fun _=>False) (fun _=>Classical.propDecidable False) univ y).mp hy).2
    · simp [wingForbiddenBase,wingShort,hx,Fintype.card_fin]
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact ((@mem_filter (Fin d) (fun _=>False) (fun _=>Classical.propDecidable False) univ y).mp hy).2
  · by_cases hx:x∈X
    · have hh:(univ.filter (fun y:Fin d=>y∉R))=univ\R:=by ext y; simp
      simp only [wingForbiddenBase,hx,and_true,wingShort,ite_true]
      rw [hh,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      simp
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact ((@mem_filter (Fin d) (fun _=>False) (fun _=>Classical.propDecidable False) univ y).mp hy).2
    · simp [wingForbiddenBase,wingShort,hx,Fintype.card_fin]
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact ((@mem_filter (Fin d) (fun _=>False) (fun _=>Classical.propDecidable False) univ y).mp hy).2
def selectedStar {V:Type*} (W:Finset V) (z:V) (x y:V):Prop:=
 x∈W∧y∈W∧x≠y∧(x=z∨y=z)
theorem selectedStarDegreeSum {V:Type*} [Fintype V] [DecidableEq V] (W:Finset V) (z:V) (hz:z∈W):
 ∑ x:V,(univ.filter (selectedStar W z x)).card=2*(W.card-1) := by
  classical
  have hdeg (x:V):(univ.filter (selectedStar W z x)).card=if x=z then W.card-1 else if x∈W then 1 else 0:=by
    by_cases hx:x=z
    · subst x
      have hh:univ.filter (selectedStar W z z)=W.erase z:=by ext y; simp [selectedStar,hz,ne_comm,and_comm]
      rw [hh,card_erase_of_mem hz,ite_eq_left rfl]
    · by_cases hw:x∈W
      · have hh:univ.filter (selectedStar W z x)={z}:=by
          ext y
          by_cases hy:y=z
          · subst y; simp [selectedStar,hx,hw,hz]
          · simp [selectedStar,hx,hw,hy]
        rw [hh,card_singleton,ite_eq_right hx,ite_eq_left hw]
      · simp [selectedStar,hx,hw]
  simp_rw [hdeg]
  have h:=sum_erase_add (s:=(univ:Finset V)) (fun x=>if x=z then W.card-1 else if x∈W then 1 else 0) (mem_univ z)
  have hh:∑ x∈(univ:Finset V).erase z,(if x=z then W.card-1 else if x∈W then 1 else 0)=W.card-1:=by
    trans ∑ x∈(univ:Finset V).erase z,(if x∈W then 1 else 0)
    · apply sum_congr rfl
      intro x hx
      exact ite_eq_right (mem_erase.mp hx).1
    · rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have hEq:((univ:Finset V).erase z).filter (fun x=>x∈W)=W.erase z:=by ext x; simp [and_comm]
      rw [hEq,card_erase_of_mem hz]
      rfl
  rw [hh,ite_eq_left rfl] at h
  omega
#print axioms wingLift_left_degree
#print axioms wingLift_right_degree
#print axioms wingLift_common_degree
#print axioms wingBaseDegree
#print axioms selectedStarDegreeSum
end ShapeReduction
