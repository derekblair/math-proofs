import WindowSeedFrame
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
def windowOneMark {d:ℕ} (x:Fin d):Prop:=1≤x.val∧x.val≤d/2
def windowOneJ {d:ℕ}:Fin d⊕Fin d⊕Fin 1→Fin d⊕Fin d⊕Fin 1→Prop
 | .inl x,.inr (.inl y)=>windowOneMark x∧x=y
 | .inr (.inl y),.inl x=>windowOneMark x∧x=y
 | _,_=>False
def windowOneF {d:ℕ}:Fin d⊕Fin d⊕Fin 1→Fin d⊕Fin d⊕Fin 1→Prop
 | .inl x,.inr (.inl y)=>¬(windowOneMark x∧x=y)
 | .inr (.inl y),.inl x=>¬(windowOneMark x∧x=y)
 | .inl x,.inr (.inr _)=>windowOneMark x
 | .inr (.inr _),.inl x=>windowOneMark x
 | .inr (.inl x),.inr (.inr _)=>windowOneMark x
 | .inr (.inr _),.inr (.inl x)=>windowOneMark x
 | _,_=>False
theorem windowOneMark_card (d:ℕ) (_hd:2≤d):((univ:Finset (Fin d)).filter windowOneMark).card=d/2:=by
  classical
  let f:Fin (d/2)↪Fin d:=⟨fun i=>⟨i.val+1,by have :=i.isLt; omega⟩,by intro a b h; apply Fin.ext; have hh:=congrArg Fin.val h; change a.val+1=b.val+1 at hh; omega⟩
  have hEq:(univ.filter windowOneMark)=univ.map f:=by
    ext x
    constructor
    · intro h
      have hx:1≤x.val∧x.val≤d/2:=(mem_filter.mp h).2
      let y:Fin (d/2):=⟨x.val-1,by omega⟩
      exact mem_map.mpr ⟨y,mem_univ _,Fin.ext (by change x.val-1+1=x.val; omega)⟩
    · intro h
      obtain ⟨y,_,hy⟩:=mem_map.mp h
      have hh:y.val+1=x.val:=congrArg Fin.val hy
      have hlt:=y.isLt
      exact mem_filter.mpr ⟨mem_univ _,by unfold windowOneMark; omega⟩
  rw [hEq,card_map,card_univ,Fintype.card_fin]
theorem window_one_seed (d:ℕ) (hd:2≤d) (hpar:d%2=0):GoodSeed d (2*d+1) (2*d+d/2) := by
  classical
  let V:=Fin d⊕Fin d⊕Fin 1
  let J:=windowOneJ (d:=d)
  let F:=windowOneF (d:=d)
  have hJs:∀ x y:V,J x y↔J y x:=by
    rintro (x|(x|x)) (y|(y|y)) <;> simp [J,windowOneJ]
  have hJl:∀ x:V,¬J x x:=by rintro (x|(x|x)) <;> simp [J,windowOneJ]
  have hJdis:∀ x y:V,J x y→¬lowSeedG x y:=by
    rintro (x|(x|x)) (y|(y|y)) <;> simp [J,windowOneJ,lowSeedG]
  have hFs:∀ x y:V,F x y↔F y x:=by rintro (x|(x|x)) (y|(y|y)) <;> simp [F,windowOneF]
  have hFl:∀ x:V,¬F x x:=by rintro (x|(x|x)) <;> simp [F,windowOneF]
  have hFbase:∀ x y:V,lowSeedG x y→¬F x y:=by
    rintro (x|(x|x)) (y|(y|y)) <;> simp [F,windowOneF,lowSeedG,windowOneMark] <;> omega
  have hFJ:∀ x y:V,J x y→¬F x y:=by rintro (x|(x|x)) (y|(y|y)) <;> simp [J,F,windowOneJ,windowOneF]
  have hJleft (x:Fin d):(univ.filter (J (.inl x))).card=if windowOneMark x then 1 else 0:=by
    rw [filter_sum_card,filter_sum_card]
    by_cases h:windowOneMark x
    · have he:(univ.filter (fun y:Fin d=>x=y))={x}:=by ext y; simp [eq_comm]
      simp [J,windowOneJ,h,he]
    · simp [J,windowOneJ,h]
  have hJright (x:Fin d):(univ.filter (J (.inr (.inl x)))).card=if windowOneMark x then 1 else 0:=by
    rw [filter_sum_card,filter_sum_card]
    by_cases h:windowOneMark x
    · have he:(univ.filter (fun y:Fin d=>windowOneMark y∧y=x))={x}:=by
        ext y
        by_cases hy:y=x
        · subst y; simp [h]
        · simp [hy]
      simp [J,windowOneJ,h,he]
    · have he:(univ.filter (fun y:Fin d=>windowOneMark y∧y=x))=∅:=by
        ext y
        by_cases hy:y=x
        · subst y; simp [h]
        · simp [hy]
      simp [J,windowOneJ,h,he]
  have hJcommon (x:Fin 1):(univ.filter (J (.inr (.inr x)))).card=0:=by
    rw [filter_sum_card,filter_sum_card]
    simp [J,windowOneJ]
  have hJsum:∑ x:V,(univ.filter (J x)).card=2*(d/2):=by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp_rw [hJleft,hJright,hJcommon]
    have hsum:∑ x:Fin d,(if windowOneMark x then 1 else 0)=d/2:=by
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,windowOneMark_card d hd]
      rfl
    simp_rw [hsum]
    simp
    omega
  have hFd:∀ x:V,(univ.filter (F x)).card=d:=by
    intro x
    rw [filter_sum_card,filter_sum_card]
    rcases x with x|(x|x)
    · by_cases h:windowOneMark x
      · have hE:(univ.filter (fun y:Fin d=>¬x=y))=univ.erase x:=by ext y; simp [ne_comm]
        simp [F,windowOneF,h,hE,card_erase_of_mem (mem_univ x),Fintype.card_fin]
        omega
      · simp [F,windowOneF,h,Fintype.card_fin]
    · by_cases h:windowOneMark x
      · have hE:(univ.filter (fun y:Fin d=>¬(windowOneMark y∧y=x)))=univ.erase x:=by
          ext y
          by_cases hy:y=x
          · subst y; simp [h]
          · simp [hy]
        simp only [F,windowOneF,filter_false,card_empty,filter_true,card_univ,Fintype.card_fin,h,zero_add]
        rw [hE,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin]
        omega
      · have hE:(univ.filter (fun y:Fin d=>¬(windowOneMark y∧y=x)))=univ:=by
          ext y
          by_cases hy:y=x
          · subst y; simp [h]
          · simp [hy]
        simp only [F,windowOneF,filter_false,card_empty,h,zero_add]
        rw [hE,card_univ,Fintype.card_fin]
        simp
    · simp [F,windowOneF,windowOneMark_card d hd]
      omega
  have hcross:∀ x y:Fin d,¬F (.inl x) (.inr (.inl y))→J (.inl x) (.inr (.inl y)):=by
    intro x y h
    simpa [F,J,windowOneF,windowOneJ] using h
  have hh:=window_seed_frame d 1 (d/2) (by omega) (by decide) J F hJs hJl hJdis hJsum hFs hFl hFd hFbase hFJ (fun x y h=>Or.inl (Or.inr (hcross x y h)))
  convert hh using 1 <;> omega
#print axioms window_one_seed
end ShapeReduction
