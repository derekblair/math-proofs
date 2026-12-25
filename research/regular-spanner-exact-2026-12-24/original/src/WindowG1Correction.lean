import WindowG0Upper
open Finset Classical
namespace ShapeReduction
theorem odd_degree_one_high (n:ℕ) (hn:3≤n) (ho:n%2=1):
 ∃ P:Fin n→Fin n→Prop,(∀ x y,P x y↔P y x)∧(∀ x,¬P x x)∧
 (∀ x,(univ.filter (P x)).card=if x.val=n-1 then 2 else 1):=by
  classical
  obtain ⟨Q,hQs,hQl,hQd⟩:=odd_degree_one_low n (n-2) hn ho (by omega) (by omega)
  let P:=fun x y=>x≠y∧¬Q x y
  refine ⟨P,by intro x y; simp [P,ne_comm,hQs],by intro x; simp [P],?_⟩
  intro x
  have he:univ.filter (P x)=univ.erase x\(univ.filter (Q x)):=by ext y; simp [P,ne_comm]
  have hsub:(univ.filter (Q x))⊆univ.erase x:=by
    intro y hy
    have h:Q x y:=(mem_filter.mp hy).2
    exact mem_erase.mpr ⟨fun he=>hQl x (he ▸ h),mem_univ _⟩
  have hh:(univ.filter (P x)).card=if x.val=n-1 then 2 else 1:=by
    rw [he,card_sdiff_of_subset hsub,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,hQd]
    split_ifs <;> omega
  convert hh using 1
  congr 2
theorem stripG1_correction (p:ℕ) (hp:3≤p):
 ∃ Q:((Fin (2*p-1)⊕Fin 1)⊕Fin (p+1))→((Fin (2*p-1)⊕Fin 1)⊕Fin (p+1))→Prop,
 (∀ x y,Q x y↔Q y x)∧(∀ x,¬Q x x)∧
 (∀ x,(univ.filter (Q (.inl (.inl x)))).card=if x.val=2*p-2 then 2 else 1)∧
 (∀ x,(univ.filter (Q (.inl (.inr x)))).card=0)∧
 (∀ x,(univ.filter (Q (.inr x))).card=p)∧
 (∀ x y,¬Q (.inl (.inl x)) (.inl (.inr y))):=by
  classical
  let V:=Fin (2*p-1)⊕Fin 1
  let f:Fin (2*p-1)↪V:=⟨Sum.inl,Sum.inl_injective⟩
  obtain ⟨P,hPs,hPl,hPd⟩:=odd_degree_one_high (2*p-1) (by omega) (by omega)
  let A:=liftRelation f P
  let B:V→Fin (p+1)→Prop:=fun _ _=>False
  let C:Fin (p+1)→Fin (p+1)→Prop:=fun x y=>x≠y
  let Q:=sumLift A B C
  have hAL (x:Fin (2*p-1)):(univ.filter (A (.inl x))).card=if x.val=2*p-2 then 2 else 1:=by
    have hh:2*p-1-1=2*p-2:=by omega
    have ht:=(liftRelation_degree f P x).trans (hPd x)
    rw [hh] at ht
    exact ht
  have hAR (x:Fin 1):(univ.filter (A (.inr x))).card=0:=liftRelation_degree_outside f P _ (by simp [f])
  have hB (x:V):(@Finset.filter (Fin (p+1)) (B x) (fun _=>Classical.propDecidable _) univ).card=0:=by
    have hh:(univ.filter (B x)).card=0:=by simp [B]
    convert hh using 1
    congr 2
  have hBc (y:Fin (p+1)):(@Finset.filter V (fun x=>B x y) (fun _=>Classical.propDecidable _) univ).card=0:=by
    have hh:(univ.filter (fun x=>B x y)).card=0:=by simp [B]
    convert hh using 1
    congr 2
  refine ⟨Q,sumLift_symm A B C (liftRelation_symm f P hPs) (fun x y=>ne_comm),sumLift_loopless A B C (liftRelation_loopless f P hPl) (by simp [C]),?_,?_,?_,?_⟩
  · intro x
    have hh:=sumLift_left_degree A B C (.inl x)
    rw [hAL,hB (.inl x),add_zero] at hh
    exact hh
  · intro x
    have hh:=sumLift_left_degree A B C (.inr x)
    rw [hAR,hB (.inr x),add_zero] at hh
    exact hh
  · intro x
    have hh:=sumLift_right_degree A B C x
    have hc:(univ.filter (C x)).card=p:=by
      have heq:univ.filter (C x)=univ.erase x:=by ext y; simp [C,ne_comm]
      rw [heq,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      omega
    have he:(@Finset.filter (Fin (p+1)) (C x) (fun _=>Classical.propDecidable _) univ).card=p:=by
      convert hc using 1
      congr 2
    rw [hBc x,he,zero_add] at hh
    exact hh
  · intro x y
    rintro ⟨u,v,hu,hv,h⟩
    change Sum.inl v=Sum.inr y at hv
    cases hv
#print axioms stripG1_correction
end ShapeReduction
