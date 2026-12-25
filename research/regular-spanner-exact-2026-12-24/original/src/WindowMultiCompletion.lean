import WindowBlockBase
open Finset Classical
namespace ShapeReduction
theorem window_multistar_completion {d p:ℕ} {I:Type*} [Fintype I] [DecidableEq I]
 (hd:1≤d) (hp:1≤p) (hpd:p≤d+1)
 (R X:I→Finset (Fin d)) (z:I→Fin d)
 (hz:∀ i,z i∈R i) (hR0:∀ i x,x∈R i→x.val≠0) (hX0:∀ i x,x∈X i→x.val≠0)
 (hRd:∀ i j,i≠j→Disjoint (R i) (R j)) (hXd:∀ i j,i≠j→Disjoint (X i) (X j))
 (S:(Fin d⊕Fin d)→(Fin d⊕Fin d)→Prop) (B:(Fin d⊕Fin d)→Fin p→Prop)
 (hSs:∀ x y,S x y↔S y x) (hSl:∀ x,¬S x x)
 (hSn:∀ x y,S x y→wingNonhub x∧wingNonhub y)
 (hSB:∀ x y,S x y→¬blockBase R X x y)
 (hST:∀ x y,S x y→¬multiStar (fun i=>(R i).disjSum (X i)) (fun i=>Sum.inl (z i)) x y)
 (hSd:∀ x,(univ.filter (S x)).card≤blockShort R X x)
 (hBn:∀ x y,B x y→wingNonhub x)
 (hBdeg:∀ x,(univ.filter (B x)).card=blockShort R X x-(univ.filter (S x)).card)
 (hBcol:∀ y,(univ.filter (fun x=>B x y)).card=d+1-p):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+((∑ i,((R i).card+(X i).card))-Fintype.card I)):=by
  classical
  let W:=Fin d⊕Fin d
  let U (i:I):Finset W:=(R i).disjSum (X i)
  let T:=multiStar U (fun i=>Sum.inl (z i))
  let A:=fun x y=>blockBase R X x y∨S x y
  have hUd:∀ i j,i≠j→Disjoint (U i) (U j):=by
    intro i j h
    apply disjoint_left.mpr
    rintro (x|x) hx hy
    · exact disjoint_left.mp (hRd i j h) (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy)
    · exact disjoint_left.mp (hXd i j h) (inr_mem_disjSum.mp hx) (inr_mem_disjSum.mp hy)
  have hTsum:=multiStar_sum U (fun i=>Sum.inl (z i)) (fun i=>inl_mem_disjSum.mpr (hz i)) hUd
  have hTsum':∑ x:W,(univ.filter (T x)).card=2*((∑ i,((R i).card+(X i).card))-Fintype.card I):=by
    rw [Nat.mul_sub]
    have hc (i:I):(U i).card=(R i).card+(X i).card:=by exact card_disjSum _ _
    simp_rw [hc] at hTsum
    exact hTsum
  have hTs:∀ x y:W,T x y↔T y x:=by
    intro x y
    simp [T,multiStar,selectedStar,ne_comm,or_comm,and_left_comm]
  have hTl:∀ x:W,¬T x x:=by intro x; simp [T,multiStar,selectedStar]
  have hUn:∀ i x,x∈U i→wingNonhub x:=by
    intro i x hx
    rcases x with x|x
    · exact hR0 i x (inl_mem_disjSum.mp hx)
    · exact hX0 i x (inr_mem_disjSum.mp hx)
  have hTn:∀ x y:W,T x y→wingNonhub x∧wingNonhub y:=by
    rintro x y ⟨i,hi⟩
    exact ⟨hUn i x hi.1,hUn i y hi.2.1⟩
  have hAs:∀ x y:W,A x y↔A y x:=by
    rintro (x|x) (y|y) <;> simp [A,blockBase,hSs]
  have hAl:∀ x:W,¬A x x:=by rintro (x|x) <;> simp [A,blockBase,hSl]
  have hAL:∀ x y,A (.inl x) (.inl y)→x.val≠0∧y.val≠0:=by
    intro x y h
    exact hSn _ _ (h.resolve_left (by simp [blockBase]))
  have hAR:∀ x y,A (.inr x) (.inr y)→x.val≠0∧y.val≠0:=by
    intro x y h
    exact hSn _ _ (h.resolve_left (by simp [blockBase]))
  have hWing (x:W):(univ.filter (A x)).card+(univ.filter (B x)).card=d:=by
    have hEq:univ.filter (A x)=(univ.filter (blockBase R X x))∪(univ.filter (S x)):=by ext y; simp [A]
    have hD:Disjoint (univ.filter (blockBase R X x)) (univ.filter (S x)):=by
      apply disjoint_left.mpr
      intro y hy hs
      exact hSB _ _ (mem_filter.mp hs).2 (mem_filter.mp hy).2
    rw [hEq,card_union_of_disjoint hD,blockBase_degree,hBdeg]
    have h1:=hSd x
    have h2:=blockShort_le R X x
    omega
  have hAT:∀ x y:W,T x y→¬A x y:=by
    intro x y ht ha
    rcases ha with hb|hs
    · obtain ⟨i,hi⟩:=ht
      rcases x with x|x <;> rcases y with y|y
      · exact hb
      · exact hb ⟨i,inl_mem_disjSum.mp hi.1,inr_mem_disjSum.mp hi.2.1⟩
      · exact hb ⟨i,inl_mem_disjSum.mp hi.2.1,inr_mem_disjSum.mp hi.1⟩
      · exact hb
    · exact hST _ _ hs ht
  have hCov:∀ x y:Fin d,¬A (.inl x) (.inr y)→T (.inl x) (.inr y)∨∃ w,T (.inl x) w∧T w (.inr y):=by
    intro x y h
    have hx:blockCross R X x y:=by by_contra hn; exact h (Or.inl hn)
    obtain ⟨i,hi,hj⟩:=hx
    by_cases he:x=z i
    · exact Or.inl ⟨i,inl_mem_disjSum.mpr hi,inr_mem_disjSum.mpr hj,by simp,Or.inl (congrArg Sum.inl he)⟩
    · exact Or.inr ⟨.inl (z i),⟨i,inl_mem_disjSum.mpr hi,inl_mem_disjSum.mpr (hz i),fun h=>he (Sum.inl.inj h),Or.inr rfl⟩,⟨i,inl_mem_disjSum.mpr (hz i),inr_mem_disjSum.mpr hj,by simp,Or.inl rfl⟩⟩
  exact window_wing_frame hd hp hpd T A B hTs hTl hTn hTsum' hAs hAl hAL hAR hBn (by intro x; convert hWing x using 2; congr 2) hBcol hAT hCov
#print axioms window_multistar_completion
end ShapeReduction
