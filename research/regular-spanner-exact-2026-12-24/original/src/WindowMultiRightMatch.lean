import WindowMultiAllocate
import MatchingRelationSubset
open Finset Classical
namespace ShapeReduction
theorem window_multistar_right_matching {d p:ℕ} {I:Type*} [Fintype I] [DecidableEq I]
 (hd:1≤d) (hp:1≤p) (hpd:p≤d+1)
 (R X:I→Finset (Fin d)) (z:I→Fin d)
 (hz:∀ i,z i∈R i) (hR0:∀ i x,x∈R i→x.val≠0) (hX0:∀ i x,x∈X i→x.val≠0)
 (hRd:∀ i j,i≠j→Disjoint (R i) (R j)) (hXd:∀ i j,i≠j→Disjoint (X i) (X j))
 (hRp:∀ i,(R i).card≤p) (hXp:∀ i,(X i).card≤p)
 (i:I) (l:ℕ) (hl:2*l≤(X i).card)
 (hbal:2*(∑ j,(R j).card*(X j).card)=(d+1-p)*p+2*l):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+((∑ i,((R i).card+(X i).card))-Fintype.card I)):=by
  classical
  let W:=Fin d⊕Fin d
  let f:Fin d↪W:=⟨Sum.inr,Sum.inr_injective⟩
  obtain ⟨T,hTX,hTc,Q,hQs,hQl,hQsupp,hQdeg⟩:=matching_relation_on_subset (X i) l hl
  let S:=liftRelation f Q
  have hSrr (x:Fin d):(univ.filter (S (.inr x))).card=(univ.filter (Q x)).card:=liftRelation_degree f Q x
  have hSll (x:Fin d):(univ.filter (S (.inl x))).card=0:=liftRelation_degree_outside f Q _ (by simp [f])
  have hSn:∀ x y:W,S x y→wingNonhub x∧wingNonhub y:=by
    rintro x y ⟨u,v,rfl,rfl,h⟩
    obtain ⟨hu,hv⟩:=hQsupp _ _ h
    exact ⟨hX0 i u (hTX hu),hX0 i v (hTX hv)⟩
  have hSB:∀ x y:W,S x y→¬blockBase R X x y:=by
    rintro x y ⟨u,v,rfl,rfl,h⟩
    simp [f,blockBase]
  have hST:∀ x y:W,S x y→¬multiStar (fun j=>(R j).disjSum (X j)) (fun j=>Sum.inl (z j)) x y:=by
    rintro x y ⟨u,v,rfl,rfl,h⟩
    simp [f,multiStar,selectedStar]
  have hSd:∀ x:W,(univ.filter (S x)).card≤blockShort R X x:=by
    rintro (x|x)
    · rw [hSll]; omega
    · rw [hSrr,hQdeg]
      by_cases hx:x∈T
      · rw [ite_eq_left hx,blockShort_right R X hXd i x (hTX hx)]
        exact card_pos.mpr ⟨z i,hz i⟩
      · simp [hx]
  have hshort (x:W):blockShort R X x≤p:=by
    rcases x with x|x
    · by_cases hx:∃ j,x∈R j
      · obtain ⟨j,hj⟩:=hx
        rw [blockShort_left R X hRd j x hj]
        exact hXp j
      · rw [blockShort_unselected_left R X x (fun j h=>hx ⟨j,h⟩)]; omega
    · by_cases hx:∃ j,x∈X j
      · obtain ⟨j,hj⟩:=hx
        rw [blockShort_right R X hXd j x hj]
        exact hRp j
      · rw [blockShort_unselected_right R X x (fun j h=>hx ⟨j,h⟩)]; omega
  have hSp (x:W):blockShort R X x-(univ.filter (S x)).card≤p:=le_trans (Nat.sub_le _ _) (hshort x)
  have hsum:∑ x:W,(univ.filter (S x)).card=2*l:=by
    rw [Fintype.sum_sum_type]
    simp_rw [hSll,hSrr,hQdeg]
    rw [sum_const_zero,zero_add,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,hTc]
    rfl
  exact window_multistar_allocate hd hp hpd R X z hz hR0 hX0 hRd hXd S
    (liftRelation_symm f Q hQs) (liftRelation_loopless f Q hQl) hSn hSB hST hSd hSp (by rw [hsum]; exact hbal)
#print axioms window_multistar_right_matching
end ShapeReduction
