import OneSeedUpper
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
theorem window_base_degree_sum (d p:ℕ) (hd:1≤d):
 ∑ x:(Fin d⊕Fin d⊕Fin p),(univ.filter (lowSeedG x)).card=2*(2*p+2*d-2) := by
  classical
  let V:=Fin d⊕Fin d⊕Fin p
  let G:=lowSeedG (d:=d) (m:=p)
  let u:Fin d:=⟨0,by omega⟩
  have hu0:u.val=0:=rfl
  have hzero (x:Fin d):x.val=0↔x=u:=by exact ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  have hGleft (x:Fin d):(univ.filter (G (.inl x))).card=if x=u then d-1+p else 1:=by
    rw [filter_sum_card,filter_sum_card]
    by_cases hx:x=u
    · subst x
      have h:(univ.filter (fun y:Fin d=>u≠y))=univ.erase u:=by ext y; simp [ne_comm]
      simp only [G,lowSeedG,hu0,true_or,and_true,filter_false,card_empty,filter_true,card_univ,Fintype.card_fin,zero_add,ite_true]
      rw [h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    · have hx0:x.val≠0:=fun h=>hx ((hzero x).1 h)
      have h:(univ.filter (fun y:Fin d=>x≠y∧y.val=0))={u}:=by ext y; simp [hzero]; exact fun h=>h ▸ hx
      simp [G,lowSeedG,hx0,hx,h]
  have hGright (x:Fin d):(univ.filter (G (.inr (.inl x)))).card=if x=u then d-1+p else 1:=by
    rw [filter_sum_card,filter_sum_card]
    by_cases hx:x=u
    · subst x
      have h:(univ.filter (fun y:Fin d=>u≠y))=univ.erase u:=by ext y; simp [ne_comm]
      simp only [G,lowSeedG,hu0,true_or,and_true,filter_false,card_empty,filter_true,card_univ,Fintype.card_fin,zero_add,ite_true]
      rw [h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    · have hx0:x.val≠0:=fun h=>hx ((hzero x).1 h)
      have h:(univ.filter (fun y:Fin d=>x≠y∧y.val=0))={u}:=by ext y; simp [hzero]; exact fun h=>h ▸ hx
      simp [G,lowSeedG,hx0,hx,h]
  have hGcommon (x:Fin p):(univ.filter (G (.inr (.inr x)))).card=2:=by
    rw [filter_sum_card,filter_sum_card]
    have h:(univ.filter (fun y:Fin d=>y.val=0))={u}:=by ext y; simp [hzero]
    simp [G,lowSeedG,h]
  have hsum:∑ x:V,(univ.filter (G x)).card=2*(2*p+2*d-2):=by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp_rw [hGleft,hGright,hGcommon]
    have hstar:∑ x:Fin d,(if x=u then d-1+p else 1)=d-1+p+(d-1):=by
      have hh:=sum_erase_add (s:=(univ:Finset (Fin d))) (fun x=>if x=u then d-1+p else 1) (mem_univ u)
      have hsum':∑ x∈(univ:Finset (Fin d)).erase u,(if x=u then d-1+p else 1)=d-1:=by
        trans ∑ _x∈(univ:Finset (Fin d)).erase u,1
        · exact sum_congr rfl (fun x hx=>ite_eq_right (mem_erase.mp hx).1)
        · rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
          rfl
      rw [hsum',ite_eq_left rfl] at hh
      omega
    simp_rw [hstar]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (d-1+p+(d-1))+((d-1+p+(d-1))+p*2)=2*(2*p+2*d-2)
    omega
  exact hsum
theorem window_seed_frame (d p Jcost:ℕ) (hd:1≤d) (hp:1≤p)
 (J F:(Fin d⊕Fin d⊕Fin p)→(Fin d⊕Fin d⊕Fin p)→Prop)
 (hJs:∀ x y,J x y↔J y x) (hJl:∀ x,¬J x x)
 (hJdis:∀ x y,J x y→¬lowSeedG x y)
 (hJsum:∑ x,(univ.filter (J x)).card=2*Jcost)
 (hFs:∀ x y,F x y↔F y x) (hFl:∀ x,¬F x x)
 (hFd:∀ x,(univ.filter (F x)).card=d)
 (hFbase:∀ x y,lowSeedG x y→¬F x y) (hFJ:∀ x y,J x y→¬F x y)
 (hcross:∀ (x y:Fin d),¬F (.inl x) (.inr (.inl y))→
   (lowSeedG (m:=p) (.inl x) (.inr (.inl y))∨J (.inl x) (.inr (.inl y)))∨
   ∃ z,(lowSeedG (.inl x) z∨J (.inl x) z)∧(lowSeedG z (.inr (.inl y))∨J z (.inr (.inl y)))) :
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+Jcost) := by
  classical
  let V:=Fin d⊕Fin d⊕Fin p
  let G:V→V→Prop:=fun x y=>lowSeedG x y∨J x y
  let u:Fin d:=⟨0,by omega⟩
  have hu0:u.val=0:=rfl
  have hV:Fintype.card V=2*d+p:=by simp [V,Fintype.card_sum]; omega
  have hbaseSymm:∀ x y:V,lowSeedG x y↔lowSeedG y x:=by
    intro x y
    rcases x with x|x <;> rcases y with y|y
    · simp [lowSeedG,ne_comm,or_comm]
    · rcases y with y|y <;> simp [lowSeedG]
    · rcases x with x|x <;> simp [lowSeedG]
    · rcases x with x|x <;> rcases y with y|y <;> simp [lowSeedG,ne_comm,or_comm]
  have hGs:∀ x y:V,G x y↔G y x:=fun x y=>or_congr (hbaseSymm x y) (hJs x y)
  have hGl:∀ x:V,¬G x x:=by
    rintro (x|x)
    · simp [G,lowSeedG,hJl]
    · rcases x with x|x <;> simp [G,lowSeedG,hJl]
  have hdis:∀ x y,G x y→¬F x y:=fun x y h=>h.elim (hFbase x y) (hFJ x y)
  have hCov:∀ x y:V,x≠y→¬F x y→G x y∨∃ z,G x z∧G z y:=by
    intro x y hxy hF
    rcases x with x|x <;> rcases y with y|y
    · have hne:x≠y:=fun h=>hxy (congrArg Sum.inl h)
      by_cases hx:x=u
      · exact Or.inl (Or.inl (by simp [lowSeedG,hx,hu0]; exact hx ▸ hne))
      by_cases hy:y=u
      · exact Or.inl (Or.inl (by simp [lowSeedG,hy,hu0]; exact hx))
      exact Or.inr ⟨.inl u,Or.inl (by simp [lowSeedG,hx,hu0]),Or.inl (by simp [lowSeedG,Ne.symm hy,hu0])⟩
    · rcases y with y|y
      · exact hcross x y hF
      · by_cases hx:x=u
        · exact Or.inl (Or.inl (by simp [lowSeedG,hx,hu0]))
        · exact Or.inr ⟨.inl u,Or.inl (by simp [lowSeedG,hx,hu0]),Or.inl (by simp [lowSeedG,hu0])⟩
    · rcases x with x|x
      · rcases hcross y x ((not_congr (hFs _ _)).mp hF) with h|⟨z,h1,h2⟩
        · exact Or.inl ((hGs _ _).mp h)
        · exact Or.inr ⟨z,(hGs _ _).mp h2,(hGs _ _).mp h1⟩
      · by_cases hy:y=u
        · exact Or.inl (Or.inl (by simp [lowSeedG,hy,hu0]))
        · exact Or.inr ⟨.inl u,Or.inl (by simp [lowSeedG,hu0]),Or.inl (by simp [lowSeedG,Ne.symm hy,hu0])⟩
    · rcases x with x|x <;> rcases y with y|y
      · have hne:x≠y:=fun h=>hxy (congrArg (fun z:Fin d=>(Sum.inr (Sum.inl z):V)) h)
        by_cases hx:x=u
        · exact Or.inl (Or.inl (by simp [lowSeedG,hx,hu0]; exact hx ▸ hne))
        by_cases hy:y=u
        · exact Or.inl (Or.inl (by simp [lowSeedG,hy,hu0]; exact hx))
        exact Or.inr ⟨.inr (.inl u),Or.inl (by simp [lowSeedG,hx,hu0]),Or.inl (by simp [lowSeedG,Ne.symm hy,hu0])⟩
      · by_cases hx:x=u
        · exact Or.inl (Or.inl (by simp [lowSeedG,hx,hu0]))
        · exact Or.inr ⟨.inr (.inl u),Or.inl (by simp [lowSeedG,hx,hu0]),Or.inl (by simp [lowSeedG,hu0])⟩
      · by_cases hy:y=u
        · exact Or.inl (Or.inl (by simp [lowSeedG,hy,hu0]))
        · exact Or.inr ⟨.inr (.inl u),Or.inl (by simp [lowSeedG,hu0]),Or.inl (by simp [lowSeedG,Ne.symm hy,hu0])⟩
      · exact Or.inr ⟨.inl u,Or.inl (by simp [lowSeedG,hu0]),Or.inl (by simp [lowSeedG,hu0])⟩
  have hdegree (x:V):(univ.filter (G x)).card=(univ.filter (lowSeedG x)).card+(univ.filter (J x)).card:=by
    have hEq:univ.filter (G x)=(univ.filter (lowSeedG x))∪(univ.filter (J x)):=by ext y; simp [G]
    have hD:Disjoint (univ.filter (lowSeedG x)) (univ.filter (J x)):=by
      rw [disjoint_left]
      intro y hy hj
      exact hJdis x y (mem_filter.mp hj).2 (mem_filter.mp hy).2
    rw [hEq,card_union_of_disjoint hD]
  have hsum:∑ x:V,(univ.filter (G x)).card=2*(2*p+2*d-2+Jcost):=by
    simp_rw [hdegree]
    rw [sum_add_distrib,window_base_degree_sum d p hd,hJsum]
    omega
  have hseed:=goodSeed_of_relations (V:=V) G F (k:=d+p-1) (d:=d) (e:=2*p+2*d-2+Jcost) (by omega) hGs hGl hFs hFl hFd hdis hCov (by
    convert hsum using 1
    apply sum_congr rfl
    intro x _
    congr 1
    ext y
    simp)
  rw [hV] at hseed
  exact hseed
#print axioms window_base_degree_sum
#print axioms window_seed_frame
end ShapeReduction
