import WindowESum
open Finset Classical
namespace ShapeReduction
theorem window_stripE_seed (d p a b c m:ℕ) (δ:Bool)
 (hp:3≤p) (hpd:p≤d+1) (ha:a<p) (hb:2≤b) (hbp:b≤p) (hcp:c≤p) (hm:m<c)
 (hpackR:p+a+b≤d-1) (hpackX:p+c≤d-1)
 (hpar:(p*a)%2=if δ then 1 else 0)
 (hbal:2*((p+a)*p+b*c)=(d+1-p)*p+(p*a+2*m+(if δ then 1 else 0))):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+(p+a+p+b+c-2)):=by
  classical
  have hd:1≤d:=by omega
  let zero:Fin d:=⟨0,by omega⟩
  let U:Finset (Fin d):=univ.erase zero
  have hU:U.card=d-1:=by simp [U,card_erase_of_mem (mem_univ _)]
  let r:Fin 2→ℕ:=fun i=>if i=0 then p+a else b
  let s:Fin 2→ℕ:=fun i=>if i=0 then p else c
  have hr:∑ i,r i≤U.card:=by simp [Fin.sum_univ_two,r,hU]; omega
  have hs:∑ i,s i≤U.card:=by simp [Fin.sum_univ_two,s,hU]; omega
  obtain ⟨R,hR,hRd⟩:=pack_finset_blocks (univ:Finset (Fin 2)) r U hr
  obtain ⟨X,hX,hXd⟩:=pack_finset_blocks (univ:Finset (Fin 2)) s U hs
  have hRc (i:Fin 2):(R i).card=r i:=(hR i (mem_univ _)).2
  have hXc (i:Fin 2):(X i).card=s i:=(hX i (mem_univ _)).2
  have hR0 (i:Fin 2) (x:Fin d) (hx:x∈R i):x.val≠0:=by
    intro he
    exact (mem_erase.mp ((hR i (mem_univ _)).1 hx)).1 (Fin.ext he)
  have hX0 (i:Fin 2) (x:Fin d) (hx:x∈X i):x.val≠0:=by
    intro he
    exact (mem_erase.mp ((hX i (mem_univ _)).1 hx)).1 (Fin.ext he)
  have hRR (i:Fin 2):(R i).Nonempty:=card_pos.mp (by rw [hRc]; dsimp [r]; split_ifs <;> omega)
  let z (i:Fin 2):Fin d:=Classical.choose (hRR i)
  have hz (i:Fin 2):z i∈R i:=Classical.choose_spec (hRR i)
  have hRd' (i j:Fin 2) (h:i≠j):Disjoint (R i) (R j):=hRd i (mem_univ _) j (mem_univ _) h
  have hXd' (i j:Fin 2) (h:i≠j):Disjoint (X i) (X j):=hXd i (mem_univ _) j (mem_univ _) h
  have hX0c:(X 0).card=p:=by rw [hXc]; simp [s]
  have hX1c:(X 1).card=c:=by rw [hXc]; simp [s]
  let E:(X 0:Finset (Fin d))≃Fin p:=(Fintype.equivFin _).trans (finCongr (by simpa using hX0c))
  let F:(X 1:Finset (Fin d))≃Fin c:=(Fintype.equivFin _).trans (finCongr (by simpa using hX1c))
  let W:=Fin d⊕Fin d
  let f:Fin p⊕Fin c↪W:=⟨fun u=>match u with | .inl u=>.inr (E.symm u).val | .inr u=>.inr (F.symm u).val,by
    rintro (u|u) (v|v) h
    · exact congrArg Sum.inl (E.symm.injective (Subtype.ext (Sum.inr.inj h)))
    · have hh:(E.symm u).val=(F.symm v).val:=Sum.inr.inj h
      exact False.elim (disjoint_left.mp (hXd' 0 1 (by decide)) (E.symm u).property (hh.symm ▸ (F.symm v).property))
    · have hh:(F.symm u).val=(E.symm v).val:=Sum.inr.inj h
      exact False.elim (disjoint_left.mp (hXd' 0 1 (by decide)) (E.symm v).property (hh ▸ (F.symm u).property))
    · exact congrArg Sum.inr (F.symm.injective (Subtype.ext (Sum.inr.inj h)))⟩
  obtain ⟨Q,hQs,hQl,hQL,hQR⟩:=stripE_correction p a c m hp ha hm δ hpar
  let S:=liftRelation f Q
  have hf0(u:Fin p):f (.inl u)=.inr (E.symm u).val:=rfl
  have hf1(u:Fin c):f (.inr u)=.inr (F.symm u).val:=rfl
  have hFn (u:Fin p⊕Fin c):wingNonhub (f u):=by
    rcases u with u|u
    · exact hX0 0 _ (E.symm u).property
    · exact hX0 1 _ (F.symm u).property
  have hSn:∀ x y:W,S x y→wingNonhub x∧wingNonhub y:=by
    rintro x y ⟨u,v,rfl,rfl,h⟩; exact ⟨hFn u,hFn v⟩
  have hSB:∀ x y:W,S x y→¬blockBase R X x y:=by
    rintro x y ⟨(u|u),(v|v),rfl,rfl,h⟩ <;> simp [hf0,hf1,blockBase]
  have hST:∀ x y:W,S x y→¬multiStar (fun i=>(R i).disjSum (X i)) (fun i=>Sum.inl (z i)) x y:=by
    rintro x y ⟨(u|u),(v|v),rfl,rfl,h⟩ <;> simp [hf0,hf1,multiStar,selectedStar]
  have hLdeg (x:Fin d):(univ.filter (S (.inl x))).card=0:=liftRelation_degree_outside f Q _ (by rintro (u|u) <;> simp [hf0,hf1])
  have hRdeg0 (x:Fin d) (hx:x∈X 0):(univ.filter (S (.inr x))).card=a:=by
    let u:=E ⟨x,hx⟩
    have hu:f (.inl u)=Sum.inr x:=by rw [hf0]; simp [u]
    rw [←hu,liftRelation_degree,hQL]
  have hRdeg1 (x:Fin d) (hx:x∈X 1):(univ.filter (S (.inr x))).card≤2:=by
    let u:=F ⟨x,hx⟩
    have hu:f (.inr u)=Sum.inr x:=by rw [hf1]; simp [u]
    rw [←hu,liftRelation_degree,hQR]
    by_cases he:u.val=m
    · have hu':u=⟨m,hm⟩:=Fin.ext he
      have hh:=shortPath_end_degree hm
      rw [←hu'] at hh
      split_ifs <;> omega
    · simp [he]
      exact shortPath_degree_le hm u
  have hRdegOut (x:Fin d) (h0:x∉X 0) (h1:x∉X 1):(univ.filter (S (.inr x))).card=0:=by
    apply liftRelation_degree_outside f Q
    rintro (u|u) he
    · rw [hf0] at he; exact h0 ((Sum.inr.inj he) ▸ (E.symm u).property)
    · rw [hf1] at he; exact h1 ((Sum.inr.inj he) ▸ (F.symm u).property)
  have hSdSp (x:W):(univ.filter (S x)).card≤blockShort R X x∧blockShort R X x-(univ.filter (S x)).card≤p:=by
    rcases x with x|x
    · rw [hLdeg,Nat.sub_zero]
      refine ⟨Nat.zero_le _,?_⟩
      by_cases h:∃ i,x∈R i
      · obtain ⟨i,hi⟩:=h
        rw [blockShort_left R X hRd' i x hi,hXc]
        dsimp [s]; split_ifs <;> omega
      · rw [blockShort_unselected_left R X x (fun i hi=>h ⟨i,hi⟩)]; omega
    · by_cases h0:x∈X 0
      · rw [hRdeg0 x h0,blockShort_right R X hXd' 0 x h0,hRc]
        simp [r]
      · by_cases h1:x∈X 1
        · have hdeg:=hRdeg1 x h1
          rw [blockShort_right R X hXd' 1 x h1,hRc]
          simp [r]
          omega
        · have hn (i:Fin 2):x∉X i:=by fin_cases i <;> assumption
          rw [blockShort_unselected_right R X x hn,hRdegOut x h0 h1]
          omega
  have hSum:2*(∑ i,(R i).card*(X i).card)=(d+1-p)*p+∑ x,(univ.filter (S x)).card:=by
    have hsum:=liftRelation_sum f Q
    change ∑ x:W,(univ.filter (S x)).card=∑ u,(univ.filter (Q u)).card at hsum
    rw [hsum,stripE_degree_sum hm δ Q hQL hQR]
    simp_rw [hRc,hXc]
    simpa [Fin.sum_univ_two,r,s] using hbal
  have hres:=window_multistar_allocate hd (by omega) hpd R X z hz hR0 hX0 hRd' hXd' S
    (liftRelation_symm f Q hQs) (liftRelation_loopless f Q hQl) hSn hSB hST (fun x=>(hSdSp x).1) (fun x=>(hSdSp x).2) hSum
  have he:∑ i,((R i).card+(X i).card)-Fintype.card (Fin 2)=p+a+p+b+c-2:=by
    simp [Fin.sum_univ_two,hRc,hXc,r,s]
    omega
  rw [he] at hres
  exact hres
#print axioms window_stripE_seed
end ShapeReduction
