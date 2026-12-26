import WindowBetaSupport
open Finset Classical
namespace ShapeReduction
theorem betaCorrection_outside {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d)
 (Q:((Fin s⊕Fin β)⊕Fin a)→((Fin s⊕Fin β)⊕Fin a)→Prop) (x:Fin d⊕Fin d)
 (hf:∀ u,betaCorrMainEmbedding L N u≠x) (hg:∀ u,betaCorrCenterEmbedding L u≠x):
 (univ.filter (betaCorrection L N Q x)).card=0:=by
  classical
  have hh:=lift_union_degree (betaCorrMainEmbedding L N) (betaCorrCenterEmbedding L) Q optionStar (betaCorr_disjoint L N) x
  rw [liftRelation_degree_outside _ _ _ hf,liftRelation_degree_outside _ _ _ hg,add_zero] at hh
  convert hh using 1
  congr 2
theorem window_betaF_layout {d p β s a:ℕ} (hd:1≤d) (hp:1≤p) (hpd:p≤d+1)
 (hA:a=p+β) (hs:s+1≥p) (hj:s+1+a=d+1-p)
 (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d)
 (hL:∀ x,(L x).val≠0) (hN:∀ x,(N x).val≠0)
 (Q:((Fin s⊕Fin β)⊕Fin a)→((Fin s⊕Fin β)⊕Fin a)→Prop)
 (hQs:∀ x y,Q x y↔Q y x) (hQl:∀ x,¬Q x x)
 (hSup:∀ x y,¬Q (.inl (.inl x)) (.inl (.inr y)))
 (hQS:∀ x,(univ.filter (Q (.inl (.inl x)))).card=β)
 (hQY:∀ x,(univ.filter (Q (.inl (.inr x)))).card=1)
 (hQX:∀ x,(univ.filter (Q (.inr x))).card=s+1-p):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+(s+a+β)):=by
  classical
  let W:=Fin d⊕Fin d
  let R:=betaR L
  let X:=betaX N
  let z (i:Option (Fin β)):=L (.inl i)
  let S:=betaCorrection L N Q
  let U:Finset W:=(R none).disjSum (X none)
  let B:=fun x:W=>fun _:Fin p=>x∈U
  have hz (i:Option (Fin β)):z i∈R i:=by
    exact (betaR_mem L (.inl i) i).mpr rfl
  have hR0 (i:Option (Fin β)) (x:Fin d) (hx:x∈R i):x.val≠0:=by
    obtain ⟨u,rfl⟩:=betaR_support L i x hx
    exact hL u
  have hX0 (i:Option (Fin β)) (x:Fin d) (hx:x∈X i):x.val≠0:=by
    obtain ⟨u,rfl⟩:=betaX_support N i x hx
    exact hN u
  have hBn (x:W) (y:Fin p) (hx:B x y):wingNonhub x:=by
    rcases x with x|x
    · exact hR0 none x (inl_mem_disjSum.mp hx)
    · exact hX0 none x (inr_mem_disjSum.mp hx)
  have hBcard (x:W):(univ.filter (B x)).card=if x∈U then p else 0:=by
    by_cases h:x∈U <;> simp [B,h,Fintype.card_fin]
  have hBcol (y:Fin p):(univ.filter (fun x=>B x y)).card=d+1-p:=by
    have he:univ.filter (fun x=>B x y)=U:=by ext x; simp [B]
    rw [he]
    change ((betaR L none).disjSum (betaX N none)).card=d+1-p
    rw [card_disjSum,betaR_card,betaX_card]
    simpa using hj
  have hdegZ:(univ.filter (S (.inl (L (.inl none))))).card=β:=by
    have hh:=betaCorrection_center_degree L N Q none
    rw [optionStar_deg_none] at hh
    exact hh
  have hdegV (i:Fin β):(univ.filter (S (.inl (L (.inl (some i)))))).card=1:=by
    have hh:=betaCorrection_center_degree L N Q (some i)
    rw [optionStar_deg_some] at hh
    exact hh
  have hdegS (i:Fin s):(univ.filter (S (.inl (L (.inr i))))).card=β:=by
    exact (betaCorrection_main_degree L N Q (.inl (.inl i))).trans (hQS i)
  have hdegY (i:Fin β):(univ.filter (S (.inr (N (.inr i))))).card=1:=by
    exact (betaCorrection_main_degree L N Q (.inl (.inr i))).trans (hQY i)
  have hdegX (i:Fin a):(univ.filter (S (.inr (N (.inl i))))).card=s+1-p:=by
    exact (betaCorrection_main_degree L N Q (.inr i)).trans (hQX i)
  have hall (x:W):(univ.filter (S x)).card≤blockShort R X x∧(univ.filter (B x)).card=blockShort R X x-(univ.filter (S x)).card:=by
    rcases x with x|x
    · by_cases hx:∃ u,L u=x
      · obtain ⟨u,rfl⟩:=hx
        rw [hBcard,beta_block_short_left]
        rcases u with (i|i)|i
        · rw [hdegZ]
          have hu:(Sum.inl (L (.inl none)):W)∈U:=inl_mem_disjSum.mpr (hz none)
          rw [ite_eq_left hu]
          change β≤a∧p=a-β
          omega
        · rw [hdegV]
          have hu:(Sum.inl (L (.inl (some i))):W)∉U:=by
            intro h
            have hh:some i=none:=(betaR_mem L (.inl (some i)) none).mp (inl_mem_disjSum.mp h)
            cases hh
          rw [ite_eq_right hu]
          change 1≤1∧0=1-1
          omega
        · rw [hdegS]
          have hu:(Sum.inl (L (.inr i)):W)∈U:=inl_mem_disjSum.mpr ((betaR_mem L (.inr i) none).mpr trivial)
          rw [ite_eq_left hu]
          change β≤a∧p=a-β
          omega
      · have hn:∀ i,x∉R i:=fun i h=>hx (betaR_support L i x h)
        have hdeg:(univ.filter (S (.inl x))).card=0:=betaCorrection_outside L N Q _ (by
          rintro ((u|u)|u) h
          · exact hx ⟨.inr u,Sum.inl.inj h⟩
          · cases h
          · cases h) (fun u h=>hx ⟨.inl u,Sum.inl.inj h⟩)
        have hU:(Sum.inl x:W)∉U:=fun h=>hn none (inl_mem_disjSum.mp h)
        rw [hdeg,hBcard,ite_eq_right hU,blockShort_unselected_left R X x hn]
        omega
    · by_cases hx:∃ u,N u=x
      · obtain ⟨u,rfl⟩:=hx
        rw [hBcard,beta_block_short_right]
        rcases u with u|u
        · rw [hdegX]
          have hu:(Sum.inr (N (.inl u)):W)∈U:=inr_mem_disjSum.mpr ((betaX_mem N (.inl u) none).mpr trivial)
          rw [ite_eq_left hu]
          change s+1-p≤s+1∧p=s+1-(s+1-p)
          omega
        · rw [hdegY]
          have hu:(Sum.inr (N (.inr u)):W)∉U:=fun h=>(betaX_mem N (.inr u) none).mp (inr_mem_disjSum.mp h)
          rw [ite_eq_right hu]
          change 1≤1∧0=1-1
          omega
      · have hn:∀ i,x∉X i:=fun i h=>hx (betaX_support N i x h)
        have hdeg:(univ.filter (S (.inr x))).card=0:=betaCorrection_outside L N Q _ (by
          rintro ((u|u)|u) h
          · cases h
          · exact hx ⟨.inr u,Sum.inr.inj h⟩
          · exact hx ⟨.inl u,Sum.inr.inj h⟩) (fun u h=>by cases h)
        have hU:(Sum.inr x:W)∉U:=fun h=>hn none (inr_mem_disjSum.mp h)
        rw [hdeg,hBcard,ite_eq_right hU,blockShort_unselected_right R X x hn]
        omega
  have hres:=window_multistar_completion hd hp hpd R X z hz hR0 hX0 (betaR_disjoint L) (betaX_disjoint N)
    S B (betaCorrection_symm L N Q hQs) (betaCorrection_loopless L N Q hQl) (betaCorrection_nonhub L N Q hL hN)
    (betaCorrection_base_disjoint L N Q hQs hSup) (betaCorrection_star_disjoint L N Q) (fun x=>(hall x).1) hBn
    (by intro x; convert (hall x).2 using 1; congr 2) (by intro y; convert hBcol y using 1; congr 2)
  have he:∑ i,((R i).card+(X i).card)-Fintype.card (Option (Fin β))=s+a+β:=by
    rw [Fintype.sum_option]
    simp [R,X,betaR_card,betaX_card,Fintype.card_option,Fintype.card_fin]
    omega
  rwa [he] at hres
#print axioms window_betaF_layout
end ShapeReduction
