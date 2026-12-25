import ComponentLowK
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
def starSeed (k:ℕ) (x y:Fin (k+1)) : Bool := decide (x≠y ∧ (x=0 ∨ y=0))
theorem star_seed_exact (k:ℕ) :
    let A:=starSeed k
    let Q:=fun x y:Fin (k+1)=>x≠y
    (∀ x y,A x y=A y x) ∧ (∀ x,A x x=false) ∧
    (∀ x y,Q x y↔Q y x) ∧ (∀ x,¬Q x x) ∧
    (∀ x,(univ.filter (Q x)).card=k) ∧
    (∀ x y,A x y=true→Q x y) ∧ (∀ x y,Q x y→stripNear A univ x y) ∧
    (edgeSet A).card=k := by
  dsimp only
  have hs : ∀ x y,starSeed k x y=starSeed k y x:=by
    intro x y
    simp [starSeed,ne_comm,or_comm]
  have hl : ∀ x,starSeed k x x=false:=by intro x; simp [starSeed]
  refine ⟨hs,hl,fun _ _=>ne_comm,fun _ h=>h rfl,?_,?_,?_,?_⟩
  · intro x
    have h:(univ.filter (fun y:Fin (k+1)=>x≠y))=univ.erase x:=by ext y; simp [ne_comm]
    rw [h,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin]
    omega
  · intro x y h
    exact (of_decide_eq_true h).1
  · intro x y h
    by_cases hx:x=0
    · subst x
      exact Or.inr (Or.inl (by simp [starSeed,h]))
    by_cases hy:y=0
    · exact Or.inr (Or.inl (by simp [starSeed,hy,hx]))
    exact Or.inr (Or.inr ⟨0,mem_univ _,by simp [starSeed,hx],by simp [starSeed,Ne.symm hy]⟩)
  · have hd0:GraphClassRows.d (starSeed k) 0=k:=by
      rw [←nbr_card]
      have h:nbr (starSeed k) 0=univ.erase 0:=by ext y; simp [nbr,starSeed,ne_comm]
      rw [h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      omega
    have hd1:∀ x:Fin (k+1),x≠0→GraphClassRows.d (starSeed k) x=1:=by
      intro x hx
      rw [←nbr_card]
      have h:nbr (starSeed k) x={0}:=by
        ext y
        simp [nbr,starSeed,hx]
        exact fun hy=>hy ▸ hx
      rw [h,card_singleton]
    have hsum:=degreeSumEdges (starSeed k) hs hl
    have hsplit:=Finset.sum_erase_add (s:=(univ:Finset (Fin (k+1)))) (GraphClassRows.d (starSeed k)) (mem_univ 0)
    have he : (∑ x∈(univ:Finset (Fin (k+1))).erase 0, GraphClassRows.d (starSeed k) x)=k:=by
      trans ∑ _x∈(univ:Finset (Fin (k+1))).erase 0,1
      · exact sum_congr rfl (fun x hx=>hd1 x (mem_erase.mp hx).1)
      · rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
        exact Nat.add_sub_cancel k 1
    rw [he,hd0,hsum] at hsplit
    omega
#print axioms star_seed_exact
end
end ShapeReduction
