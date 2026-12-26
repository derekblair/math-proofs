import WindowFCorrection
open Finset Classical
namespace ShapeReduction
theorem stripF_correction_supported (p β s h w:ℕ) (hp:1≤p) (hβ:1≤β) (hs:1≤s)
 (hw:w%2=0) (hbound:w≤2*s-2) (hsmall:β=1→w≤s)
 (hbal:β*s+β=(p+β)*h+w):
 ∃ Q:((Fin s⊕Fin β)⊕Fin (p+β))→((Fin s⊕Fin β)⊕Fin (p+β))→Prop,
 (∀ x y,Q x y↔Q y x)∧(∀ x,¬Q x x)∧
 (∀ x,(univ.filter (Q (.inl (.inl x)))).card=β)∧
 (∀ x,(univ.filter (Q (.inl (.inr x)))).card=1)∧
 (∀ x,(univ.filter (Q (.inr x))).card=p+β-1+h)∧
 (∀ x y,¬Q (.inl (.inl x)) (.inl (.inr y))):=by
  classical
  obtain ⟨P,hPs,hPl,hPd,hPsum⟩:=low_degree_sum_exists s β w hs hβ hw hbound hsmall
  let V:=Fin s⊕Fin β
  let f:Fin s↪V:=⟨Sum.inl,Sum.inl_injective⟩
  let A:=liftRelation f P
  have hAL (x:Fin s):(univ.filter (A (.inl x))).card=(univ.filter (P x)).card:=liftRelation_degree f P x
  have hAR (x:Fin β):(univ.filter (A (.inr x))).card=0:=liftRelation_degree_outside f P _ (by simp [f])
  let a:V→ℕ:=fun x=>match x with | .inl x=>β-(univ.filter (P x)).card | .inr _=>1
  have ha (x:V):a x≤p+β:=by rcases x with x|x <;> dsimp [a] <;> omega
  have hsum:∑ x:V,a x=h*(p+β):=by
    rw [Fintype.sum_sum_type]
    have hl:∑ x:Fin s,a (.inl x)+∑ x:Fin s,(univ.filter (P x)).card=s*β:=by
      rw [←sum_add_distrib]
      calc
        _ = ∑ _x:Fin s,β := by
          apply sum_congr rfl
          intro x _
          exact Nat.sub_add_cancel (hPd x)
        _ = _ := by simp
    rw [hPsum] at hl
    have hr:∑ x:Fin β,a (.inr x)=β:=by simp [a]
    rw [hr]
    have hb:β*s=s*β:=by ring
    have hh:(p+β)*h=h*(p+β):=by ring
    omega
  obtain ⟨B,hB,hBcol⟩:=cyclic_bipartite_allocation_on a ha hsum
  let C:=fun x y:Fin (p+β)=>x≠y
  let Q:=sumLift A B C
  refine ⟨Q,sumLift_symm A B C (liftRelation_symm f P hPs) (fun x y=>ne_comm),sumLift_loopless A B C (liftRelation_loopless f P hPl) (fun x=>by simp [C]),?_,?_,?_,?_⟩
  · intro x
    have hh:=sumLift_left_degree A B C (.inl x)
    rw [hAL,hB] at hh
    have he:a (.inl x)=β-(univ.filter (P x)).card:=rfl
    rw [he] at hh
    exact hh.trans (by have :=hPd x; omega)
  · intro x
    have hh:=sumLift_left_degree A B C (.inr x)
    rw [hAR,hB] at hh
    exact hh
  · intro x
    have hh:=sumLift_right_degree A B C x
    have he:(univ.filter (C x)).card=p+β-1:=by
      have heq:univ.filter (C x)=univ.erase x:=by ext y; simp [C,ne_comm]
      rw [heq,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    have he':(@Finset.filter (Fin (p+β)) (C x) (fun _=>Classical.propDecidable _) univ).card=p+β-1:=by convert he using 1; congr 2
    rw [hBcol,he'] at hh
    exact hh.trans (by omega)
  · intro x y
    rintro ⟨u,v,hu,hv,h⟩
    change Sum.inl v=Sum.inr y at hv
    cases hv
#print axioms stripF_correction_supported
end ShapeReduction
