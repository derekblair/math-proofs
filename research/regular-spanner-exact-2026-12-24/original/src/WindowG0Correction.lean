import WindowFUpper
open Finset Classical
namespace ShapeReduction
theorem stripG0_correction (p:ℕ) (hp:3≤p) (he:p%2=0):
 ∃ Q:((Fin (2*p-2)⊕Fin 1)⊕Fin (p+1))→((Fin (2*p-2)⊕Fin 1)⊕Fin (p+1))→Prop,
 (∀ x y,Q x y↔Q y x)∧(∀ x,¬Q x x)∧
 (∀ x,(univ.filter (Q (.inl (.inl x)))).card=1)∧
 (∀ x,(univ.filter (Q (.inl (.inr x)))).card=1)∧
 (∀ x,(univ.filter (Q (.inr x))).card=p-1)∧
 (∀ x y,¬Q (.inl (.inl x)) (.inl (.inr y))):=by
  classical
  let V:=Fin (2*p-2)⊕Fin 1
  let f:Fin (2*p-2)↪V:=⟨Sum.inl,Sum.inl_injective⟩
  obtain ⟨P,hPs,hPl,hPd⟩:=regular_relation_exists (2*p-2) 1 (by omega) (by omega)
  let A:=liftRelation f P
  obtain ⟨C,hCs,hCl,hCd⟩:=odd_degree_one_low (p+1) (p-1) (by omega) (by omega) (by omega) (by omega)
  let u:Fin (p+1):=⟨p,by omega⟩
  let B:V→Fin (p+1)→Prop:=fun x y=>x=Sum.inr 0∧y=u
  let Q:=sumLift A B C
  have hAL (x:Fin (2*p-2)):(univ.filter (A (.inl x))).card=1:=(liftRelation_degree f P x).trans (hPd x)
  have hAR (x:Fin 1):(univ.filter (A (.inr x))).card=0:=liftRelation_degree_outside f P _ (by simp [f])
  have hBL (x:Fin (2*p-2)):(univ.filter (B (.inl x))).card=0:=by simp [B]
  have hBR (x:Fin 1):(univ.filter (B (.inr x))).card=1:=by
    have hx:x=0:=Subsingleton.elim _ _
    have heq:univ.filter (B (.inr x))={u}:=by ext y; simp [B,hx]
    rw [heq,card_singleton]
  have hBc (y:Fin (p+1)):(univ.filter (fun x=>B x y)).card=if y=u then 1 else 0:=by
    by_cases h:y=u
    · have heq:univ.filter (fun x=>B x y)={Sum.inr 0}:=by ext x; simp [B,h]
      rw [heq,card_singleton,ite_eq_left h]
    · simp [B,h]
  refine ⟨Q,sumLift_symm A B C (liftRelation_symm f P hPs) hCs,sumLift_loopless A B C (liftRelation_loopless f P hPl) hCl,?_,?_,?_,?_⟩
  · intro x
    have hh:=sumLift_left_degree A B C (.inl x)
    have hB':(@Finset.filter (Fin (p+1)) (B (.inl x)) (fun _=>Classical.propDecidable _) univ).card=0:=by convert hBL x using 1; congr 2
    rw [hAL,hB',add_zero] at hh
    exact hh
  · intro x
    have hh:=sumLift_left_degree A B C (.inr x)
    have hB':(@Finset.filter (Fin (p+1)) (B (.inr x)) (fun _=>Classical.propDecidable _) univ).card=1:=by convert hBR x using 1; congr 2
    rw [hAR,hB',zero_add] at hh
    exact hh
  · intro x
    have hh:=sumLift_right_degree A B C x
    have hB':(@Finset.filter V (fun y=>B y x) (fun _=>Classical.propDecidable _) univ).card=if x=u then 1 else 0:=by convert hBc x using 1; congr 2
    rw [hB',hCd] at hh
    have heq:x=u↔x.val=p:=⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
    have hpp:p+1-1=p:=by omega
    simp only [heq,hpp] at hh
    exact hh.trans (by split_ifs <;> omega)
  · intro x y
    rintro ⟨u,v,hu,hv,h⟩
    change Sum.inl v=Sum.inr y at hv
    cases hv
#print axioms stripG0_correction
end ShapeReduction
