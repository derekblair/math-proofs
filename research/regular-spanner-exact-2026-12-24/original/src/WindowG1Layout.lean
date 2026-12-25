import WindowSwapIncidence
open Finset Classical
namespace ShapeReduction
theorem window_betaG1_layout {d p s a:ℕ} (hd:1≤d) (hp:1≤p) (hpd:p≤d+1)
 (hA:a=p+1) (hs:s+1≥p) (hj:s+1+a=d+1-p)
 (L:(Option (Fin 1)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin 1)↪Fin d)
 (hL:∀ x,(L x).val≠0) (hN:∀ x,(N x).val≠0)
 (Q:((Fin s⊕Fin 1)⊕Fin a)→((Fin s⊕Fin 1)⊕Fin a)→Prop)
 (hQs:∀ x y,Q x y↔Q y x) (hQl:∀ x,¬Q x x)
 (hSup:∀ x y,¬Q (.inl (.inl x)) (.inl (.inr y)))
 (s0:Fin s) (hQS:∀ x,(univ.filter (Q (.inl (.inl x)))).card=if x=s0 then 2 else 1)
 (hQY:∀ x,(univ.filter (Q (.inl (.inr x)))).card=0)
 (hQX:∀ x,(univ.filter (Q (.inr x))).card=s+1-p):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+(s+a+1)):=by
  classical
  let W:=Fin d⊕Fin d
  let R:=betaR L
  let X:=betaX N
  let z (i:Option (Fin 1)):=L (.inl i)
  let S:=betaCorrection L N Q
  let U:Finset W:=(R none).disjSum (X none)
  let u0:W:=.inl (L (.inr s0))
  let v0:W:=.inr (N (.inr 0))
  let c0:Fin p:=⟨0,by omega⟩
  let B:=swapIncidence U u0 v0 c0
  have hu0:u0∈U:=inl_mem_disjSum.mpr ((betaR_mem L (.inr s0) none).mpr trivial)
  have hv0:v0∉U:=fun h=>(betaX_mem N (.inr 0) none).mp (inr_mem_disjSum.mp h)
  have hz (i:Option (Fin 1)):z i∈R i:=by
    exact (betaR_mem L (.inl i) i).mpr rfl
  have hR0 (i:Option (Fin 1)) (x:Fin d) (hx:x∈R i):x.val≠0:=by
    obtain ⟨u,rfl⟩:=betaR_support L i x hx
    exact hL u
  have hX0 (i:Option (Fin 1)) (x:Fin d) (hx:x∈X i):x.val≠0:=by
    obtain ⟨u,rfl⟩:=betaX_support N i x hx
    exact hN u
  have hBn (x:W) (y:Fin p) (hx:B x y):wingNonhub x:=by
    rcases hx with ⟨hu,_⟩|⟨he,_⟩
    · rcases x with x|x
      · exact hR0 none x (inl_mem_disjSum.mp hu)
      · exact hX0 none x (inr_mem_disjSum.mp hu)
    · subst x
      exact hN _
  have hBcard (x:W):(univ.filter (B x)).card=if x=u0 then p-1 else if x=v0 then 1 else if x∈U then p else 0:=by
    simpa only [Fintype.card_fin] using swapIncidence_row U u0 v0 c0 hu0 hv0 x
  have hBcol (y:Fin p):(univ.filter (fun x=>B x y)).card=d+1-p:=by
    have hh:=swapIncidence_col U u0 v0 c0 hu0 hv0 y
    change (univ.filter (fun x=>B x y)).card=U.card at hh
    rw [hh]
    change ((betaR L none).disjSum (betaX N none)).card=d+1-p
    rw [card_disjSum,betaR_card,betaX_card]
    simpa using hj
  have hdegZ:(univ.filter (S (.inl (L (.inl none))))).card=1:=by
    have hh:=betaCorrection_center_degree L N Q none
    rw [optionStar_deg_none] at hh
    exact hh
  have hdegV (i:Fin 1):(univ.filter (S (.inl (L (.inl (some i)))))).card=1:=by
    have hh:=betaCorrection_center_degree L N Q (some i)
    rw [optionStar_deg_some] at hh
    exact hh
  have hdegS (i:Fin s):(univ.filter (S (.inl (L (.inr i))))).card=if i=s0 then 2 else 1:=by
    exact (betaCorrection_main_degree L N Q (.inl (.inl i))).trans (hQS i)
  have hdegY (i:Fin 1):(univ.filter (S (.inr (N (.inr i))))).card=0:=by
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
          have hn0:(Sum.inl (L (.inl none)):W)≠u0:=by intro h; have hh:=L.injective (Sum.inl.inj h); cases hh
          have hn1:(Sum.inl (L (.inl none)):W)≠v0:=by simp [v0]
          rw [ite_eq_right hn0,ite_eq_right hn1,ite_eq_left hu]
          change 1≤a∧p=a-1
          omega
        · rw [hdegV]
          have hu:(Sum.inl (L (.inl (some i))):W)∉U:=by
            intro h
            have hh:some i=none:=(betaR_mem L (.inl (some i)) none).mp (inl_mem_disjSum.mp h)
            cases hh
          have hn0:(Sum.inl (L (.inl (some i))):W)≠u0:=by intro h; have hh:=L.injective (Sum.inl.inj h); cases hh
          have hn1:(Sum.inl (L (.inl (some i))):W)≠v0:=by simp [v0]
          rw [ite_eq_right hn0,ite_eq_right hn1,ite_eq_right hu]
          change 1≤1∧0=1-1
          omega
        · rw [hdegS]
          have hu:(Sum.inl (L (.inr i)):W)∈U:=inl_mem_disjSum.mpr ((betaR_mem L (.inr i) none).mpr trivial)
          have hn1:(Sum.inl (L (.inr i)):W)≠v0:=by simp [v0]
          by_cases hi:i=s0
          · subst i
            rw [ite_eq_left rfl,ite_eq_left rfl]
            change 2≤a∧p-1=a-2
            omega
          · have hn0:(Sum.inl (L (.inr i)):W)≠u0:=fun h=>hi (Sum.inr.inj (L.injective (Sum.inl.inj h)))
            rw [ite_eq_right hn0,ite_eq_right hn1,ite_eq_left hu,ite_eq_right hi]
            change 1≤a∧p=a-1
            omega
      · have hn:∀ i,x∉R i:=fun i h=>hx (betaR_support L i x h)
        have hdeg:(univ.filter (S (.inl x))).card=0:=betaCorrection_outside L N Q _ (by
          rintro ((u|u)|u) h
          · exact hx ⟨.inr u,Sum.inl.inj h⟩
          · cases h
          · cases h) (fun u h=>hx ⟨.inl u,Sum.inl.inj h⟩)
        have hU:(Sum.inl x:W)∉U:=fun h=>hn none (inl_mem_disjSum.mp h)
        have hn0:(Sum.inl x:W)≠u0:=fun h=>hx ⟨.inr s0,(Sum.inl.inj h).symm⟩
        have hn1:(Sum.inl x:W)≠v0:=by simp [v0]
        rw [hdeg,hBcard,ite_eq_right hn0,ite_eq_right hn1,ite_eq_right hU,blockShort_unselected_left R X x hn]
        omega
    · by_cases hx:∃ u,N u=x
      · obtain ⟨u,rfl⟩:=hx
        rw [hBcard,beta_block_short_right]
        rcases u with u|u
        · rw [hdegX]
          have hu:(Sum.inr (N (.inl u)):W)∈U:=inr_mem_disjSum.mpr ((betaX_mem N (.inl u) none).mpr trivial)
          have hn0:(Sum.inr (N (.inl u)):W)≠u0:=by simp [u0]
          have hn1:(Sum.inr (N (.inl u)):W)≠v0:=by intro h; have hh:=N.injective (Sum.inr.inj h); cases hh
          rw [ite_eq_right hn0,ite_eq_right hn1,ite_eq_left hu]
          change s+1-p≤s+1∧p=s+1-(s+1-p)
          omega
        · rw [hdegY]
          have hu:(Sum.inr (N (.inr u)):W)∉U:=fun h=>(betaX_mem N (.inr u) none).mp (inr_mem_disjSum.mp h)
          have he:u=0:=Subsingleton.elim _ _
          subst u
          have hn0:v0≠u0:=by simp [u0,v0]
          rw [ite_eq_right hn0,ite_eq_left rfl]
          change 0≤1∧1=1-0
          omega
      · have hn:∀ i,x∉X i:=fun i h=>hx (betaX_support N i x h)
        have hdeg:(univ.filter (S (.inr x))).card=0:=betaCorrection_outside L N Q _ (by
          rintro ((u|u)|u) h
          · cases h
          · exact hx ⟨.inr u,Sum.inr.inj h⟩
          · exact hx ⟨.inl u,Sum.inr.inj h⟩) (fun u h=>by cases h)
        have hU:(Sum.inr x:W)∉U:=fun h=>hn none (inr_mem_disjSum.mp h)
        have hn0:(Sum.inr x:W)≠u0:=by simp [u0]
        have hn1:(Sum.inr x:W)≠v0:=fun h=>hx ⟨.inr 0,(Sum.inr.inj h).symm⟩
        rw [hdeg,hBcard,ite_eq_right hn0,ite_eq_right hn1,ite_eq_right hU,blockShort_unselected_right R X x hn]
        omega
  have hres:=window_multistar_completion hd hp hpd R X z hz hR0 hX0 (betaR_disjoint L) (betaX_disjoint N)
    S B (betaCorrection_symm L N Q hQs) (betaCorrection_loopless L N Q hQl) (betaCorrection_nonhub L N Q hL hN)
    (betaCorrection_base_disjoint L N Q hQs hSup) (betaCorrection_star_disjoint L N Q) (fun x=>(hall x).1) hBn
    (fun x=>(hall x).2) hBcol
  have he:∑ i,((R i).card+(X i).card)-Fintype.card (Option (Fin 1))=s+a+1:=by
    rw [Fintype.sum_option]
    simp [R,X,betaR_card,betaX_card,Fintype.card_option]
    omega
  rwa [he] at hres
#print axioms window_betaG1_layout
end ShapeReduction
