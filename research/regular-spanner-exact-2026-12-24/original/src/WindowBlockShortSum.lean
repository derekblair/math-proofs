import WindowDUpper
open Finset Classical
namespace ShapeReduction
theorem blockShort_sum {d:ℕ} {I:Type*} [Fintype I] [DecidableEq I]
 (R X:I→Finset (Fin d)) (hRd:∀ i j,i≠j→Disjoint (R i) (R j))
 (hXd:∀ i j,i≠j→Disjoint (X i) (X j)):
 ∑ x:Fin d⊕Fin d,blockShort R X x=2*∑ i,(R i).card*(X i).card:=by
  classical
  have hL (x:Fin d):blockShort R X (.inl x)=∑ i,if x∈R i then (X i).card else 0:=by
    by_cases he:∃ i,x∈R i
    · obtain ⟨i,hi⟩:=he
      rw [blockShort_left R X hRd i x hi]
      have heq:∑ j:I,(if x∈R j then (X j).card else 0)=∑ j:I,(if j=i then (X i).card else 0):=by
        apply sum_congr rfl
        intro j _
        by_cases hj:j=i
        · simp [hj,hi]
        · have hn:x∉R j:=fun h=>disjoint_left.mp (hRd i j (Ne.symm hj)) hi h
          simp [hj,hn]
      rw [heq]
      simp
    · rw [blockShort_unselected_left R X x (fun i h=>he ⟨i,h⟩)]
      simp [show ∀ i,x∉R i from fun i h=>he ⟨i,h⟩]
  have hR (x:Fin d):blockShort R X (.inr x)=∑ i,if x∈X i then (R i).card else 0:=by
    by_cases he:∃ i,x∈X i
    · obtain ⟨i,hi⟩:=he
      rw [blockShort_right R X hXd i x hi]
      have heq:∑ j:I,(if x∈X j then (R j).card else 0)=∑ j:I,(if j=i then (R i).card else 0):=by
        apply sum_congr rfl
        intro j _
        by_cases hj:j=i
        · simp [hj,hi]
        · have hn:x∉X j:=fun h=>disjoint_left.mp (hXd i j (Ne.symm hj)) hi h
          simp [hj,hn]
      rw [heq]
      simp
    · rw [blockShort_unselected_right R X x (fun i h=>he ⟨i,h⟩)]
      simp [show ∀ i,x∉X i from fun i h=>he ⟨i,h⟩]
  rw [Fintype.sum_sum_type]
  simp_rw [hL,hR]
  rw [sum_comm (s:=univ),sum_comm (s:=univ) (t:=univ) (f:=fun x i=>if x∈X i then (R i).card else 0)]
  simp only [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  ring
#print axioms blockShort_sum
end ShapeReduction
