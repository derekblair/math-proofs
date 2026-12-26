import WindowLiftRelation
open Finset Classical
namespace ShapeReduction
theorem blockShort_unselected_left {d:ℕ} {I:Type*} (R X:I→Finset (Fin d)) (x:Fin d)
 (hx:∀ i,x∉R i):blockShort R X (.inl x)=0:=by
  classical
  have h:univ.filter (blockCross R X x)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨i,h1,h2⟩:=(mem_filter.mp hy).2
    exact hx i h1
  exact congrArg card h
theorem blockShort_unselected_right {d:ℕ} {I:Type*} (R X:I→Finset (Fin d)) (x:Fin d)
 (hx:∀ i,x∉X i):blockShort R X (.inr x)=0:=by
  classical
  have h:univ.filter (fun y=>blockCross R X y x)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨i,h1,h2⟩:=(mem_filter.mp hy).2
    exact hx i h2
  exact congrArg card h
theorem window_caseD_from_correction {d p:ℕ} {I:Type*} [Fintype I] [DecidableEq I]
 (hd:1≤d) (hp:1≤p) (hpd:p≤d+1)
 (R X:I→Finset (Fin d)) (z:I→Fin d) (α:I→ℕ)
 (hz:∀ i,z i∈R i) (hR0:∀ i x,x∈R i→x.val≠0) (hX0:∀ i x,x∈X i→x.val≠0)
 (hRd:∀ i j,i≠j→Disjoint (R i) (R j)) (hXd:∀ i j,i≠j→Disjoint (X i) (X j))
 (hRc:∀ i,(R i).card=p+α i) (hXc:∀ i,(X i).card=p)
 (hcount:∑ i,((R i).card+(X i).card)=d+1-p)
 (Q:Fin d→Fin d→Prop) (hQs:∀ x y,Q x y↔Q y x) (hQl:∀ x,¬Q x x)
 (hQsupp:∀ x y,Q x y→(∃ i,x∈X i)∧(∃ i,y∈X i))
 (hQdeg:∀ i x,x∈X i→(univ.filter (Q x)).card=α i):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+(d+1-p-Fintype.card I)):=by
  classical
  let W:=Fin d⊕Fin d
  let U (i:I):Finset W:=(R i).disjSum (X i)
  let f:Fin d↪W:=⟨Sum.inr,Sum.inr_injective⟩
  let S:=liftRelation f Q
  let B:=fun x:W=>fun _:Fin p=>∃ i,x∈U i
  have hSrr (x:Fin d):(univ.filter (S (.inr x))).card=(univ.filter (Q x)).card:=liftRelation_degree f Q x
  have hSll (x:Fin d):(univ.filter (S (.inl x))).card=0:=liftRelation_degree_outside f Q _ (by simp [f])
  have hU0:∀ i x,x∈U i→wingNonhub x:=by
    intro i x hx
    rcases x with x|x
    · exact hR0 i x (inl_mem_disjSum.mp hx)
    · exact hX0 i x (inr_mem_disjSum.mp hx)
  have hBdeg (x:W):(univ.filter (B x)).card=blockShort R X x-(univ.filter (S x)).card:=by
    rcases x with x|x
    · rw [hSll,Nat.sub_zero]
      by_cases he:∃ i,x∈R i
      · obtain ⟨i,hi⟩:=he
        rw [blockShort_left R X hRd i x hi,hXc]
        have hEq:univ.filter (B (.inl x))=univ:=by ext y; exact (mem_filter.trans (by simp [B]; exact ⟨i,inl_mem_disjSum.mpr hi⟩))
        rw [hEq,card_univ,Fintype.card_fin]
      · have hz:∀ i,x∉R i:=fun i hi=>he ⟨i,hi⟩
        rw [blockShort_unselected_left R X x hz]
        have hEq:univ.filter (B (.inl x))=∅:=by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨i,hi⟩:=(mem_filter.mp hy).2
          exact hz i (inl_mem_disjSum.mp hi)
        rw [hEq,card_empty]
    · rw [hSrr]
      by_cases he:∃ i,x∈X i
      · obtain ⟨i,hi⟩:=he
        rw [blockShort_right R X hXd i x hi,hRc,hQdeg i x hi]
        have hEq:univ.filter (B (.inr x))=univ:=by
          ext y
          rw [mem_filter]
          simp only [mem_univ,true_and,iff_true]
          exact ⟨i,inr_mem_disjSum.mpr hi⟩
        rw [hEq,card_univ,Fintype.card_fin]
        omega
      · have hz:∀ i,x∉X i:=fun i hi=>he ⟨i,hi⟩
        rw [blockShort_unselected_right R X x hz,Nat.zero_sub]
        have hEq:univ.filter (B (.inr x))=∅:=by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨i,hi⟩:=(mem_filter.mp hy).2
          exact hz i (inr_mem_disjSum.mp hi)
        rw [hEq,card_empty]
  have hUd:∀ i j,i≠j→Disjoint (U i) (U j):=by
    intro i j h
    apply disjoint_left.mpr
    rintro (x|x) hx hy
    · exact disjoint_left.mp (hRd i j h) (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy)
    · exact disjoint_left.mp (hXd i j h) (inr_mem_disjSum.mp hx) (inr_mem_disjSum.mp hy)
  have hBcol (y:Fin p):(univ.filter (fun x=>B x y)).card=d+1-p:=by
    have he:univ.filter (fun x=>B x y)=(univ:Finset I).biUnion U:=by ext x; simp [B]
    rw [he,card_biUnion]
    · have hh (i:I):(U i).card=(R i).card+(X i).card:=card_disjSum _ _
      simp_rw [hh]
      exact hcount
    · intro i _ j _ h
      exact hUd i j h
  have hSn:∀ x y:W,S x y→wingNonhub x∧wingNonhub y:=by
    rintro x y ⟨u,v,hu,hv,h⟩
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩:=hQsupp _ _ h
    exact ⟨hu ▸ (show wingNonhub (f u) from hX0 i u hi),hv ▸ (show wingNonhub (f v) from hX0 j v hj)⟩
  have hSB:∀ x y:W,S x y→¬blockBase R X x y:=by
    rintro x y ⟨u,v,rfl,rfl,h⟩
    simp [f,blockBase]
  have hST:∀ x y:W,S x y→¬multiStar U (fun i=>Sum.inl (z i)) x y:=by
    rintro x y ⟨u,v,rfl,rfl,h⟩
    simp [f,multiStar,selectedStar]
  have hSd:∀ x:W,(univ.filter (S x)).card≤blockShort R X x:=by
    intro x
    have hh:=hBdeg x
    by_cases he:blockShort R X x=0
    · rcases x with x|x
      · rw [hSll]
        omega
      · rw [hSrr]
        have hh0:univ.filter (Q x)=∅:=by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨⟨i,hi⟩,_⟩:=hQsupp _ _ (mem_filter.mp hy).2
          rw [blockShort_right R X hXd i x hi,hRc] at he
          omega
        rw [hh0,card_empty]
        omega
    · rcases x with x|x
      · rw [hSll]; omega
      · rw [hSrr]
        by_cases he':∃ i,x∈X i
        · obtain ⟨i,hi⟩:=he'
          rw [blockShort_right R X hXd i x hi,hRc,hQdeg i x hi]
          omega
        · exact False.elim (he (blockShort_unselected_right R X x (fun i hi=>he' ⟨i,hi⟩)))
  have hres:=window_multistar_completion hd hp hpd R X z hz hR0 hX0 hRd hXd S B
    (liftRelation_symm f Q hQs) (liftRelation_loopless f Q hQl) hSn hSB hST hSd
    (fun x y h=>by obtain ⟨i,hi⟩:=h; exact hU0 i x hi) (by intro x; convert hBdeg x using 1; congr 2) (by intro y; convert hBcol y using 1; congr 2)
  rw [hcount] at hres
  exact hres
#print axioms window_caseD_from_correction
end ShapeReduction
