import SeedFromRelations
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
theorem filter_sum_card {V W:Type*} [Fintype V] [Fintype W] (P:V⊕W→Prop) :
 (univ.filter P).card=(univ.filter (fun x:V=>P (.inl x))).card+(univ.filter (fun x:W=>P (.inr x))).card := by
  classical
  have h:(univ.filter P)=(univ.filter (fun x:V=>P (.inl x))).disjSum (univ.filter (fun x:W=>P (.inr x))) := by
    ext x
    cases x <;> simp
  rw [h,card_disjSum]
def lowSeedG {d m:ℕ} : (Fin d⊕Fin d⊕Fin m)→(Fin d⊕Fin d⊕Fin m)→Prop
 | .inl x,.inl y=>x≠y∧(x.val=0∨y.val=0)
 | .inr (.inl x),.inr (.inl y)=>x≠y∧(x.val=0∨y.val=0)
 | .inl x,.inr (.inr _)=>x.val=0
 | .inr (.inr _),.inl x=>x.val=0
 | .inr (.inl x),.inr (.inr _)=>x.val=0
 | .inr (.inr _),.inr (.inl x)=>x.val=0
 | _,_=>False
def lowSeedF {d m:ℕ} (R:Fin m→Fin m→Prop) : (Fin d⊕Fin d⊕Fin m)→(Fin d⊕Fin d⊕Fin m)→Prop
 | .inl _,.inr (.inl _)=>True
 | .inr (.inl _),.inl _=>True
 | .inr (.inr x),.inr (.inr y)=>R x y
 | _,_=>False
theorem lowSeed_exact (d m:ℕ) (hd:1≤d) (hm:d<m) (hpar:(m*d)%2=0) :
 GoodSeed (d+m-1) (2*d+m) (2*m+2*d-2) := by
  classical
  obtain ⟨R,hRs,hRl,hRd⟩:=regular_relation_exists m d hm hpar
  let V:=Fin d⊕Fin d⊕Fin m
  let G:=lowSeedG (d:=d) (m:=m)
  let F:=lowSeedF (d:=d) R
  let u:Fin d:=⟨0,by omega⟩
  have hV:Fintype.card V=2*d+m:=by simp [V,Fintype.card_sum]; omega
  have hGs:∀ x y:V,G x y↔G y x:=by
    intro x y
    rcases x with x|x <;> rcases y with y|y
    · simp [G,lowSeedG,ne_comm,or_comm]
    · rcases y with y|y <;> simp [G,lowSeedG]
    · rcases x with x|x <;> simp [G,lowSeedG]
    · rcases x with x|x <;> rcases y with y|y <;> simp [G,lowSeedG,ne_comm,or_comm]
  have hGl:∀ x:V,¬G x x:=by
    rintro (x|x)
    · simp [G,lowSeedG]
    · rcases x with x|x <;> simp [G,lowSeedG]
  have hFs:∀ x y:V,F x y↔F y x:=by
    intro x y
    rcases x with x|x <;> rcases y with y|y
    · simp [F,lowSeedF]
    · rcases y with y|y <;> simp [F,lowSeedF]
    · rcases x with x|x <;> simp [F,lowSeedF]
    · rcases x with x|x <;> rcases y with y|y <;> simp [F,lowSeedF,hRs]
  have hFl:∀ x:V,¬F x x:=by
    rintro (x|x)
    · simp [F,lowSeedF]
    · rcases x with x|x <;> simp [F,lowSeedF,hRl]
  have hFd:∀ x:V,(univ.filter (F x)).card=d:=by
    intro x
    rw [filter_sum_card,filter_sum_card]
    rcases x with x|(x|x) <;> simp [F,lowSeedF,hRd,Fintype.card_fin]
  have hdis:∀ x y:V,G x y→¬F x y:=by
    intro x y
    rcases x with x|x <;> rcases y with y|y
    · simp [G,F,lowSeedG,lowSeedF]
    · rcases y with y|y <;> simp [G,F,lowSeedG,lowSeedF]
    · rcases x with x|x <;> simp [G,F,lowSeedG,lowSeedF]
    · rcases x with x|x <;> rcases y with y|y <;> simp [G,F,lowSeedG,lowSeedF]
  have hu0:u.val=0:=rfl
  have hzero (x:Fin d):x.val=0↔x=u:=by exact ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  have hCov:∀ x y:V,x≠y→¬F x y→G x y∨∃ z,G x z∧G z y:=by
    intro x y hxy hF
    rcases x with x|x <;> rcases y with y|y
    · have hne:x≠y:=fun h=>hxy (congrArg Sum.inl h)
      by_cases hx:x=u
      · exact Or.inl (by simp [G,lowSeedG,hx,hu0]; exact hx ▸ hne)
      by_cases hy:y=u
      · exact Or.inl (by simp [G,lowSeedG,hy,hu0]; exact hx)
      exact Or.inr ⟨.inl u,by simp [G,lowSeedG,hx,hu0],by simp [G,lowSeedG,Ne.symm hy,hu0]⟩
    · rcases y with y|y
      · exact (hF True.intro).elim
      · by_cases hx:x=u
        · exact Or.inl (by simp [G,lowSeedG,hx,hu0])
        · exact Or.inr ⟨.inl u,by simp [G,lowSeedG,hx,hu0],by simp [G,lowSeedG,hu0]⟩
    · rcases x with x|x
      · exact (hF True.intro).elim
      · by_cases hy:y=u
        · exact Or.inl (by simp [G,lowSeedG,hy,hu0])
        · exact Or.inr ⟨.inl u,by simp [G,lowSeedG,hu0],by simp [G,lowSeedG,Ne.symm hy,hu0]⟩
    · rcases x with x|x <;> rcases y with y|y
      · have hne:x≠y:=fun h=>hxy (congrArg (fun z:Fin d=>(Sum.inr (Sum.inl z):V)) h)
        by_cases hx:x=u
        · exact Or.inl (by simp [G,lowSeedG,hx,hu0]; exact hx ▸ hne)
        by_cases hy:y=u
        · exact Or.inl (by simp [G,lowSeedG,hy,hu0]; exact hx)
        exact Or.inr ⟨.inr (.inl u),by simp [G,lowSeedG,hx,hu0],by simp [G,lowSeedG,Ne.symm hy,hu0]⟩
      · by_cases hx:x=u
        · exact Or.inl (by simp [G,lowSeedG,hx,hu0])
        · exact Or.inr ⟨.inr (.inl u),by simp [G,lowSeedG,hx,hu0],by simp [G,lowSeedG,hu0]⟩
      · by_cases hy:y=u
        · exact Or.inl (by simp [G,lowSeedG,hy,hu0])
        · exact Or.inr ⟨.inr (.inl u),by simp [G,lowSeedG,hu0],by simp [G,lowSeedG,Ne.symm hy,hu0]⟩
      · exact Or.inr ⟨.inl u,by simp [G,lowSeedG,hu0],by simp [G,lowSeedG,hu0]⟩
  have hGleft (x:Fin d):(univ.filter (G (.inl x))).card=if x=u then d-1+m else 1:=by
    rw [filter_sum_card,filter_sum_card]
    by_cases hx:x=u
    · subst x
      have h:(univ.filter (fun y:Fin d=>u≠y))=univ.erase u:=by ext y; simp [ne_comm]
      simp only [G,lowSeedG,hu0,true_or,and_true,filter_false,card_empty,filter_true,card_univ,Fintype.card_fin,zero_add,ite_true]
      rw [h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    · have hx0:x.val≠0:=fun h=>hx ((hzero x).1 h)
      have h:(univ.filter (fun y:Fin d=>x≠y∧y.val=0))={u}:=by ext y; simp [hzero]; exact fun h=>h ▸ hx
      simp [G,lowSeedG,hx0,hx,h]
  have hGright (x:Fin d):(univ.filter (G (.inr (.inl x)))).card=if x=u then d-1+m else 1:=by
    rw [filter_sum_card,filter_sum_card]
    by_cases hx:x=u
    · subst x
      have h:(univ.filter (fun y:Fin d=>u≠y))=univ.erase u:=by ext y; simp [ne_comm]
      simp only [G,lowSeedG,hu0,true_or,and_true,filter_false,card_empty,filter_true,card_univ,Fintype.card_fin,zero_add,ite_true]
      rw [h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    · have hx0:x.val≠0:=fun h=>hx ((hzero x).1 h)
      have h:(univ.filter (fun y:Fin d=>x≠y∧y.val=0))={u}:=by ext y; simp [hzero]; exact fun h=>h ▸ hx
      simp [G,lowSeedG,hx0,hx,h]
  have hGcommon (x:Fin m):(univ.filter (G (.inr (.inr x)))).card=2:=by
    rw [filter_sum_card,filter_sum_card]
    have h:(univ.filter (fun y:Fin d=>y.val=0))={u}:=by ext y; simp [hzero]
    simp [G,lowSeedG,h]
  have hsum:∑ x:V,(univ.filter (G x)).card=2*(2*m+2*d-2):=by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp_rw [hGleft,hGright,hGcommon]
    have hstar:∑ x:Fin d,(if x=u then d-1+m else 1)=d-1+m+(d-1):=by
      have hh:=sum_erase_add (s:=(univ:Finset (Fin d))) (fun x=>if x=u then d-1+m else 1) (mem_univ u)
      have hsum':∑ x∈(univ:Finset (Fin d)).erase u,(if x=u then d-1+m else 1)=d-1:=by
        trans ∑ _x∈(univ:Finset (Fin d)).erase u,1
        · exact sum_congr rfl (fun x hx=>ite_eq_right (mem_erase.mp hx).1)
        · rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
          rfl
      rw [hsum',ite_eq_left rfl] at hh
      omega
    simp_rw [hstar]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (d-1+m+(d-1))+((d-1+m+(d-1))+m*2)=2*(2*m+2*d-2)
    omega
  have hh:=goodSeed_of_relations (V:=V) G F (k:=d+m-1) (d:=d) (e:=2*m+2*d-2) (by omega) hGs hGl hFs hFl hFd hdis hCov hsum
  rw [hV] at hh
  exact hh
#print axioms lowSeed_exact
end ShapeReduction
