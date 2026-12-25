import LowResidueSeedUpper
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
def oneCoreG (x y:Fin 6):Prop := edgeLabel x y∈({(1,2),(1,3),(0,4),(0,5),(2,4),(3,5)}:Finset (Fin 6×Fin 6))
def oneCoreF (x y:Fin 6):Prop := edgeLabel x y∈({(0,1),(2,5),(3,4)}:Finset (Fin 6×Fin 6))
instance instDecOneCoreG (x y:Fin 6):Decidable (oneCoreG x y):=by unfold oneCoreG; infer_instance
instance instDecOneCoreF (x y:Fin 6):Decidable (oneCoreF x y):=by unfold oneCoreF; infer_instance
theorem oneCoreGs:∀ x y,oneCoreG x y↔oneCoreG y x:=by decide +kernel
theorem oneCoreGl:∀ x,¬oneCoreG x x:=by decide +kernel
theorem oneCoreFs:∀ x y,oneCoreF x y↔oneCoreF y x:=by decide +kernel
theorem oneCoreFl:∀ x,¬oneCoreF x x:=by decide +kernel
theorem oneCoreGd:∀ x,(univ.filter (oneCoreG x)).card=2:=by decide +kernel
theorem oneCoreFd:∀ x,(univ.filter (oneCoreF x)).card=1:=by decide +kernel
theorem oneCoreDis:∀ x y,oneCoreG x y → ¬oneCoreF x y:=by decide +kernel
theorem oneCoreCover:∀ x y,x≠y → ¬oneCoreF x y → oneCoreG x y∨∃ z,oneCoreG x z∧oneCoreG z y:=by decide +kernel
theorem oneCoreHub:∀ x,x=0∨x=1∨oneCoreG x 0∨oneCoreG x 1:=by decide +kernel
theorem oneCoreHubDegree:((univ:Finset (Fin 6)).filter (fun x=>x=0∨x=1)).card=2:=by decide +kernel
def oneSeedG {m:ℕ}:Fin 6⊕Fin m→Fin 6⊕Fin m→Prop
 | .inl x,.inl y=>oneCoreG x y
 | .inl x,.inr _=>x=0∨x=1
 | .inr _,.inl x=>x=0∨x=1
 | .inr _,.inr _=>False
def oneSeedF {m:ℕ} (R:Fin m→Fin m→Prop):Fin 6⊕Fin m→Fin 6⊕Fin m→Prop
 | .inl x,.inl y=>oneCoreF x y
 | .inr x,.inr y=>R x y
 | _,_=>False
theorem oneSeed_exact (m:ℕ) (hm:m%2=0):GoodSeed (m+4) (m+6) (2*m+6) := by
  classical
  have hR:∃ R:Fin m→Fin m→Prop, (∀ x y,R x y↔R y x) ∧ (∀ x,¬R x x) ∧ (∀ x,(univ.filter (R x)).card=1):=by
    by_cases h0:m=0
    · subst m
      exact ⟨fun _ _=>False,by intro x; exact Fin.elim0 x,by intro x; exact Fin.elim0 x,by intro x; exact Fin.elim0 x⟩
    · exact regular_relation_exists m 1 (by omega) (by simpa using hm)
  obtain ⟨R,hRs,hRl,hRd⟩:=hR
  let V:=Fin 6⊕Fin m
  let G:=oneSeedG (m:=m)
  let F:=oneSeedF R
  have hV:Fintype.card V=m+6:=by simp [V,Fintype.card_sum]; omega
  have hGs:∀ x y:V,G x y↔G y x:=by
    rintro (x|x) (y|y) <;> simp [G,oneSeedG,oneCoreGs]
  have hGl:∀ x:V,¬G x x:=by rintro (x|x) <;> simp [G,oneSeedG,oneCoreGl]
  have hFs:∀ x y:V,F x y↔F y x:=by rintro (x|x) (y|y) <;> simp [F,oneSeedF,oneCoreFs,hRs]
  have hFl:∀ x:V,¬F x x:=by rintro (x|x) <;> simp [F,oneSeedF,oneCoreFl,hRl]
  have hFd:∀ x:V,(univ.filter (F x)).card=1:=by
    intro x
    rw [filter_sum_card]
    rcases x with x|x
    · have hh:(@Finset.filter (Fin 6) (oneCoreF x) (instDecOneCoreF x) univ).card=1:=oneCoreFd x
      have hEq:(univ.filter (fun y:Fin 6=>F (.inl x) (.inl y)))=(@Finset.filter (Fin 6) (oneCoreF x) (instDecOneCoreF x) univ):=by ext y; simp [F,oneSeedF]
      rw [hEq,hh]
      simp [F,oneSeedF]
    · simp [F,oneSeedF,hRd]
  have hdis:∀ x y:V,G x y→¬F x y:=by
    rintro (x|x) (y|y) <;> simp [G,F,oneSeedG,oneSeedF]
    exact oneCoreDis x y
  have hccommon (x:Fin 6) (y:Fin m):G (.inl x) (.inr y)∨∃ z,G (.inl x) z∧G z (.inr y):=by
    rcases oneCoreHub x with h|h|h|h
    · exact Or.inl (by simp [G,oneSeedG,h])
    · exact Or.inl (by simp [G,oneSeedG,h])
    · exact Or.inr ⟨.inl 0,h,by simp [G,oneSeedG]⟩
    · exact Or.inr ⟨.inl 1,h,by simp [G,oneSeedG]⟩
  have hCov:∀ x y:V,x≠y→¬F x y→G x y∨∃ z,G x z∧G z y:=by
    rintro (x|x) (y|y) hxy hF
    · have hne:x≠y:=fun h=>hxy (congrArg Sum.inl h)
      rcases oneCoreCover x y hne hF with h|⟨z,h1,h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨.inl z,h1,h2⟩
    · exact hccommon x y
    · rcases hccommon y x with h|⟨z,h1,h2⟩
      · exact Or.inl ((hGs _ _).1 h)
      · exact Or.inr ⟨z,(hGs _ _).1 h2,(hGs _ _).1 h1⟩
    · exact Or.inr ⟨.inl 0,by simp [G,oneSeedG],by simp [G,oneSeedG]⟩
  have hGcore (x:Fin 6):(univ.filter (G (.inl x))).card=2+(if x=0∨x=1 then m else 0):=by
    rw [filter_sum_card]
    have hEq:(univ.filter (fun y:Fin 6=>G (.inl x) (.inl y)))=(@Finset.filter (Fin 6) (oneCoreG x) (instDecOneCoreG x) univ):=by ext y; simp [G,oneSeedG]
    rw [hEq,oneCoreGd]
    by_cases hx:x=0∨x=1 <;> simp [G,oneSeedG,hx,Fintype.card_fin]
  have hGcommon (x:Fin m):(univ.filter (G (.inr x))).card=2:=by
    rw [filter_sum_card]
    have hEq:(univ.filter (fun y:Fin 6=>G (.inr x) (.inl y)))=(univ.filter (fun y:Fin 6=>y=0∨y=1)):=by ext y; simp [G,oneSeedG]
    rw [hEq,oneCoreHubDegree]
    simp [G,oneSeedG]
  have hsum:∑ x:V,(univ.filter (G x)).card=2*(2*m+6):=by
    rw [Fintype.sum_sum_type]
    simp_rw [hGcore,hGcommon]
    rw [sum_add_distrib,sum_const,sum_const,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    have hh:∑ x:Fin 6,(if x=0∨x=1 then m else 0)=2*m:=by
      rw [←sum_filter,sum_const,nsmul_eq_mul,oneCoreHubDegree]
      rfl
    rw [hh]
    change 6*2+2*m+m*2=2*(2*m+6)
    omega
  have hseed:=goodSeed_of_relations (V:=V) G F (k:=m+4) (d:=1) (e:=2*m+6) (by omega) hGs hGl hFs hFl hFd hdis hCov hsum
  rw [hV] at hseed
  exact hseed
theorem residue_one_seed_upper {k q:ℕ} (hk:5≤k) (hq:1≤q)
 (hpar:((q*(k+1)+1)*k)%2=0):GoodSeed k (q*(k+1)+1) (q*(k+1)+1-q+(k-3)) := by
  let m:=k-4
  have hkpar:k%2=0:=by
    by_contra! h
    have hk1:k%2=1:=by omega
    have hn1:(q*(k+1)+1)%2=1:=by rw [Nat.add_mod,Nat.mul_mod,show (k+1)%2=0 by omega,mul_zero]; decide
    rw [Nat.mul_mod,hn1,hk1] at hpar
    contradiction
  have hme:m%2=0:=by dsimp [m]; omega
  have hs:=oneSeed_exact m hme
  have hK:m+4=k:=by dsimp [m]; omega
  rw [hK] at hs
  have hext:=goodSeed_extend (q-1) hs
  have hn:(q-1)*(k+1)+(m+6)=q*(k+1)+1:=by
    have hq':q=q-1+1:=by omega
    conv_rhs=>rw [hq',add_mul,one_mul]
    omega
  have he:(q-1)*k+(2*m+6)=q*(k+1)+1-q+(k-3):=by
    have hqk:q*(k+1)=q*k+q:=by rw [mul_add,mul_one]
    have hq':q=q-1+1:=by omega
    have hqk':q*k=(q-1)*k+k:=by conv_lhs=>rw [hq',add_mul,one_mul]
    omega
  rw [hn,he] at hext
  exact hext
#print axioms oneSeed_exact
#print axioms residue_one_seed_upper
end ShapeReduction
