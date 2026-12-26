import WindowDCompletion
import WindowSplitDegrees
open Finset Classical
namespace ShapeReduction
theorem degree_regular_on_block {W:Type*} [Fintype W] [DecidableEq W]
 (X:Finset W) (p a:ℕ) (hX:X.card=p) (ha:a<p) (he:(p*a)%2=0):
 ∃ Q:W→W→Prop,(∀ x y,Q x y↔Q y x)∧(∀ x,¬Q x x)∧
 (∀ x y,Q x y→x∈X∧y∈X)∧
 (∀ x,(univ.filter (Q x)).card=if x∈X then a else 0):=by
  classical
  let E:X≃Fin p:=(Fintype.equivFin X).trans (finCongr (by simpa using hX))
  let f:Fin p↪W:=E.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨P,hPs,hPl,hPd⟩:=regular_relation_exists p a ha he
  let Q:=liftRelation f P
  refine ⟨Q,liftRelation_symm f P hPs,liftRelation_loopless f P hPl,?_,?_⟩
  · rintro x y ⟨u,v,hu,hv,h⟩
    exact ⟨hu ▸ (E.symm u).property,hv ▸ (E.symm v).property⟩
  · intro x
    by_cases hx:x∈X
    · let u:=E ⟨x,hx⟩
      have hf:f u=x:=by simp [f,u]
      rw [←hf,ite_eq_left (hf ▸ hx)]
      exact (liftRelation_degree f P u).trans (hPd u)
    · rw [ite_eq_right hx]
      exact liftRelation_degree_outside f P x (fun u hu=>hx (hu ▸ (E.symm u).property))
theorem degree_two_blocks {W:Type*} [Fintype W] [DecidableEq W]
 (X Y:Finset W) (p a b:ℕ) (hp:2≤p) (hX:X.card=p) (hY:Y.card=p) (hXY:Disjoint X Y)
 (ha:a<p) (hb:b=a∨b=a+1) (hpar:(p*(a+b))%2=0):
 ∃ Q:W→W→Prop,(∀ x y,Q x y↔Q y x)∧(∀ x,¬Q x x)∧
 (∀ x y,Q x y→x∈X∪Y∧y∈X∪Y)∧
 (∀ x,(univ.filter (Q x)).card=if x∈X then a else if x∈Y then b else 0):=by
  classical
  let E:X≃Fin p:=(Fintype.equivFin X).trans (finCongr (by simpa using hX))
  let F:Y≃Fin p:=(Fintype.equivFin Y).trans (finCongr (by simpa using hY))
  let f:Fin p⊕Fin p↪W:=⟨fun u=>match u with | .inl u=>(E.symm u).val | .inr u=>(F.symm u).val,by
    rintro (u|u) (v|v) h
    · exact congrArg Sum.inl (E.symm.injective (Subtype.ext h))
    · change (E.symm u).val=(F.symm v).val at h
      exact False.elim (disjoint_left.mp hXY (E.symm u).property (h.symm ▸ (F.symm v).property))
    · change (F.symm u).val=(E.symm v).val at h
      exact False.elim (disjoint_left.mp hXY (E.symm v).property (h ▸ (F.symm u).property))
    · exact congrArg Sum.inr (F.symm.injective (Subtype.ext h))⟩
  have hP:∃ P:(Fin p⊕Fin p)→(Fin p⊕Fin p)→Prop,(∀ x y,P x y↔P y x)∧(∀ x,¬P x x)∧
       (∀ x,(univ.filter (P (.inl x))).card=a)∧(∀ x,(univ.filter (P (.inr x))).card=b):=by
    rcases hb with he|he
    · subst b
      let G:Fin p⊕Fin p≃Fin (2*p):=(Fintype.equivFin _).trans (finCongr (by simp; omega))
      obtain ⟨P,hPs,hPl,hPd⟩:=regular_relation_exists (2*p) a (by omega) (by rw [Nat.mul_assoc]; simp)
      let P':(Fin p⊕Fin p)→(Fin p⊕Fin p)→Prop:=fun x y=>P (G x) (G y)
      have hdeg (x:Fin p⊕Fin p):(univ.filter (P' x)).card=a:=by
        have hh:(univ.filter (P' x)).card=(univ.filter (P (G x))).card:=by
          apply card_bij (fun y _=>G y)
          · intro y hy
            exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
          · intro y _ z _ h
            exact G.injective h
          · intro y hy
            exact ⟨G.symm y,mem_filter.mpr ⟨mem_univ _,by simpa [P'] using (mem_filter.mp hy).2⟩,G.apply_symm_apply y⟩
        exact hh.trans (hPd _)
      exact ⟨P',fun x y=>hPs _ _,fun x=>hPl _,fun x=>hdeg _,fun x=>hdeg _⟩
    · subst b
      have he:p%2=0:=by
        rw [Nat.mul_mod] at hpar
        have h:(a+(a+1))%2=1:=by omega
        rw [h,mul_one,Nat.mod_mod] at hpar
        exact hpar
      exact split_even_unequal_degrees p a hp he ha
  obtain ⟨P,hPs,hPl,hPa,hPb⟩:=hP
  let Q:=liftRelation f P
  have hfX (u:Fin p):f (.inl u)∈X:=(E.symm u).property
  have hfY (u:Fin p):f (.inr u)∈Y:=(F.symm u).property
  have hmem (u:Fin p⊕Fin p):f u∈X∪Y:=by cases u with | inl u=>exact mem_union_left _ (hfX u) | inr u=>exact mem_union_right _ (hfY u)
  refine ⟨Q,liftRelation_symm f P hPs,liftRelation_loopless f P hPl,?_,?_⟩
  · rintro x y ⟨u,v,hu,hv,h⟩
    exact ⟨hu ▸ hmem u,hv ▸ hmem v⟩
  · intro x
    by_cases hx:x∈X
    · let u:=E ⟨x,hx⟩
      have hu:f (.inl u)=x:=by change (E.symm (E ⟨x,hx⟩)).val=x; simp
      rw [ite_eq_left hx,←hu]
      exact (liftRelation_degree f P (.inl u)).trans (hPa u)
    · by_cases hy:x∈Y
      · let u:=F ⟨x,hy⟩
        have hu:f (.inr u)=x:=by change (F.symm (F ⟨x,hy⟩)).val=x; simp
        rw [ite_eq_right hx,ite_eq_left hy,←hu]
        exact (liftRelation_degree f P (.inr u)).trans (hPb u)
      · rw [ite_eq_right hx,ite_eq_right hy]
        apply liftRelation_degree_outside f P x
        rintro (u|u) h
        · exact hx (h ▸ hfX u)
        · exact hy (h ▸ hfY u)
#print axioms degree_regular_on_block
#print axioms degree_two_blocks
end ShapeReduction
