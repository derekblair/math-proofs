import WindowMultiStar
open Finset Classical
namespace ShapeReduction
def blockCross {d:ℕ} {I:Type*} (R X:I→Finset (Fin d)) (x y:Fin d):Prop:=
 ∃ i,x∈R i∧y∈X i
def blockBase {d:ℕ} {I:Type*} (R X:I→Finset (Fin d)):
 Fin d⊕Fin d→Fin d⊕Fin d→Prop
 | .inl x,.inr y=>¬blockCross R X x y
 | .inr y,.inl x=>¬blockCross R X x y
 | _,_=>False
noncomputable def blockShort {d:ℕ} {I:Type*} (R X:I→Finset (Fin d)):
 Fin d⊕Fin d→ℕ
 | .inl x=>(univ.filter (blockCross R X x)).card
 | .inr y=>(univ.filter (fun x=>blockCross R X x y)).card
theorem blockBase_degree {d:ℕ} {I:Type*} (R X:I→Finset (Fin d)) (x:Fin d⊕Fin d):
 (univ.filter (blockBase R X x)).card=d-blockShort R X x:=by
  classical
  rw [filter_sum_card]
  rcases x with x|x
  · have hz:univ.filter (fun y=>blockBase R X (.inl x) (.inl y))=∅:=by ext y; rw [mem_filter]; simp [blockBase]
    have he:univ.filter (fun y=>blockBase R X (.inl x) (.inr y))=univ\(univ.filter (blockCross R X x)):=by ext y; rw [mem_filter,mem_sdiff,mem_filter]; simp [blockBase]
    rw [hz,he,card_empty,zero_add,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    rfl
  · have hz:univ.filter (fun y=>blockBase R X (.inr x) (.inr y))=∅:=by ext y; rw [mem_filter]; simp [blockBase]
    have he:univ.filter (fun y=>blockBase R X (.inr x) (.inl y))=univ\(univ.filter (fun y=>blockCross R X y x)):=by ext y; rw [mem_filter,mem_sdiff,mem_filter]; simp [blockBase]
    rw [hz,he,card_empty,add_zero,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    rfl
theorem blockShort_le {d:ℕ} {I:Type*} (R X:I→Finset (Fin d)) (x:Fin d⊕Fin d):
 blockShort R X x≤d:=by
  classical
  rcases x with x|x
  · simpa [blockShort] using (card_le_univ (s:=univ.filter (blockCross R X x)))
  · simpa [blockShort] using (card_le_univ (s:=univ.filter (fun y=>blockCross R X y x)))
theorem blockShort_left {d:ℕ} {I:Type*} (R X:I→Finset (Fin d))
 (hdis:∀ i j,i≠j→Disjoint (R i) (R j)) (i:I) (x:Fin d) (hx:x∈R i):
 blockShort R X (.inl x)=(X i).card:=by
  classical
  have he:univ.filter (blockCross R X x)=X i:=by
    ext y
    rw [mem_filter]
    simp only [mem_univ,true_and,blockCross]
    constructor
    · rintro ⟨j,hj,hy⟩
      have hji:j=i:=by by_contra hn; exact disjoint_left.mp (hdis j i hn) hj hx
      simpa [hji] using hy
    · exact fun hy=>⟨i,hx,hy⟩
  exact congrArg card he
theorem blockShort_right {d:ℕ} {I:Type*} (R X:I→Finset (Fin d))
 (hdis:∀ i j,i≠j→Disjoint (X i) (X j)) (i:I) (x:Fin d) (hx:x∈X i):
 blockShort R X (.inr x)=(R i).card:=by
  classical
  have he:univ.filter (fun y=>blockCross R X y x)=R i:=by
    ext y
    rw [mem_filter]
    simp only [mem_univ,true_and,blockCross]
    constructor
    · rintro ⟨j,hy,hj⟩
      have hji:j=i:=by by_contra hn; exact disjoint_left.mp (hdis j i hn) hj hx
      simpa [hji] using hy
    · exact fun hy=>⟨i,hy,hx⟩
  exact congrArg card he
#print axioms blockBase_degree
#print axioms blockShort_left
#print axioms blockShort_right
end ShapeReduction
