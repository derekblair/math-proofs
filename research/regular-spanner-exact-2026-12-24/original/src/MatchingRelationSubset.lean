import CyclicAllocation
open Finset Classical
namespace ShapeReduction
theorem matching_relation_on_subset {V:Type*} [Fintype V] [DecidableEq V]
 (S:Finset V) (l:ℕ) (hl:2*l≤S.card):
 ∃ T⊆S,T.card=2*l∧∃ R:V→V→Prop,
 (∀ x y,R x y↔R y x)∧(∀ x,¬R x x)∧
 (∀ x y,R x y→x∈T∧y∈T)∧
 (∀ x,(univ.filter (R x)).card=if x∈T then 1 else 0) := by
  classical
  obtain ⟨T,hTS,hTc⟩:=exists_subset_card_eq hl
  by_cases h0:l=0
  · have hT:T=∅:=card_eq_zero.mp (by omega)
    exact ⟨T,hTS,hTc,fun _ _=>False,by simp,by simp,by simp,by simp [hT]⟩
  have hcard:Fintype.card T=2*l:=by simpa using hTc
  let E:T≃Fin (2*l):=(Fintype.equivFin T).trans (finCongr hcard)
  obtain ⟨P,hPs,hPl,hPd⟩:=regular_relation_exists (2*l) 1 (by omega) (by omega)
  let R:V→V→Prop:=fun x y=>∃ hx:x∈T,∃ hy:y∈T,P (E ⟨x,hx⟩) (E ⟨y,hy⟩)
  refine ⟨T,hTS,hTc,R,?_,?_,?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨hx,hy,h⟩
      exact ⟨hy,hx,(hPs _ _).1 h⟩
    · rintro ⟨hy,hx,h⟩
      exact ⟨hx,hy,(hPs _ _).1 h⟩
  · rintro x ⟨hx,hy,h⟩
    exact hPl _ h
  · rintro x y ⟨hx,hy,_⟩
    exact ⟨hx,hy⟩
  · intro x
    by_cases hx:x∈T
    · have hh:(univ.filter (R x)).card=(univ.filter (P (E ⟨x,hx⟩))).card:=by
        apply card_bij (fun y hy=>E ⟨y,by obtain ⟨_,hy',_⟩:=(mem_filter.mp hy).2; exact hy'⟩)
        · intro y hy
          obtain ⟨_,_,h⟩:=(mem_filter.mp hy).2
          exact mem_filter.mpr ⟨mem_univ _,h⟩
        · intro y hy z hz h
          exact congrArg Subtype.val (E.injective h)
        · intro y hy
          let z:=E.symm y
          refine ⟨z.val,mem_filter.mpr ⟨mem_univ _,hx,z.property,?_⟩,?_⟩
          · simpa [z] using (mem_filter.mp hy).2
          · exact E.apply_symm_apply y
      rw [ite_eq_left hx]
      have hc:=hh.trans (hPd (E ⟨x,hx⟩))
      convert hc using 1
      congr 1
      ext y
      simp
    · have hh:univ.filter (R x)=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨h,_,_⟩:=(mem_filter.mp hy).2
        exact hx h
      have hc:(univ.filter (R x)).card=0:=by rw [hh,card_empty]
      rw [ite_eq_right hx]
      convert hc using 1
      congr 1
      ext y
      simp
#print axioms matching_relation_on_subset
end ShapeReduction
