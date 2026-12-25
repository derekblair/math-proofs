import GlobalTwoStrong
open Finset GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
def finiteFar (A:Fin n→Fin n→Bool) (x y:Fin n) : Prop :=
  x≠y ∧ A x y=false ∧ ¬∃ z:Fin n,A x z=true∧A z y=true
instance instDecidableFiniteFar (A:Fin n→Fin n→Bool) (x y:Fin n) : Decidable (finiteFar A x y):=by unfold finiteFar; infer_instance
def farSet (A:Fin n→Fin n→Bool) (x:Fin n) : Finset (Fin n):=univ.filter (finiteFar A x)
def possiblePartner (A:Fin n→Fin n→Bool) (x y:Fin n) : Prop :=
  finiteFar A x y ∨ (x≠y∧A x y=false∧(farSet A y).card<2)
instance instDecidablePossiblePartner (A:Fin n→Fin n→Bool) (x y:Fin n) : Decidable (possiblePartner A x y):=by unfold possiblePartner; infer_instance
def localTwoFactorConditions (A:Fin n→Fin n→Bool) : Prop :=
  ∀ x,(farSet A x).card≤2 ∧ 2≤(univ.filter (possiblePartner A x)).card
instance instDecidableLocalTwoFactorConditions (A:Fin n→Fin n→Bool) : Decidable (localTwoFactorConditions A):=by unfold localTwoFactorConditions; infer_instance
theorem finiteFar_symm (A:Fin n→Fin n→Bool) (hs:∀ x y,A x y=A y x) (x y:Fin n) :
    finiteFar A x y↔finiteFar A y x:=by
  unfold finiteFar
  constructor <;> rintro ⟨h1,h2,h3⟩
  · refine ⟨h1.symm,by rw [hs]; exact h2,?_⟩
    rintro ⟨z,hz1,hz2⟩
    exact h3 ⟨z,by rw [hs]; exact hz2,by rw [hs]; exact hz1⟩
  · refine ⟨h1.symm,by rw [hs]; exact h2,?_⟩
    rintro ⟨z,hz1,hz2⟩
    exact h3 ⟨z,by rw [hs]; exact hz2,by rw [hs]; exact hz1⟩
open Classical in
theorem localTwoFactorConditions_necessary (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hn:n=k+3) (hs:∀ x y,A x y=A y x)
    (hAQ:∀ x y,A x y=true→Q x y) (hQs:∀ x y,Q x y↔Q y x)
    (hQd:∀ x,(univ.filter (Q x)).card=k) (hQl:∀ x,¬Q x x)
    (hCov:∀ x y,Q x y→stripNear A univ x y) :
    localTwoFactorConditions A := by
  let F:=partnerComplement Q
  have hdegree:∀ x,(nbr F x).card=2:=by
    intro x
    rw [nbr_card,partnerComplement_degree Q (k:=k) (d:=2) (by omega) hQd hQl]
  have hsF:∀ x y,F x y=F y x:=partnerComplement_symm Q hQs
  have hFar:∀ x,farSet A x⊆nbr F x:=by
    intro x y hy
    have ⟨hne,hA,hno⟩:=(mem_filter.mp hy).2
    have hnQ:¬Q x y:=by
      intro hh
      rcases hCov x y hh with h|h|⟨z,_,h1,h2⟩
      · exact hne h
      · rw [hA] at h; contradiction
      · exact hno ⟨z,h1,h2⟩
    exact mem_filter.mpr ⟨mem_univ _,by simp [F,partnerComplement,hne,hnQ]⟩
  intro x
  refine ⟨by have hh:=card_le_card (hFar x); rw [hdegree] at hh; exact hh,?_⟩
  have hP:nbr F x⊆univ.filter (possiblePartner A x):=by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hf:F x y=true:=(mem_filter.mp hy).2
    by_cases h:finiteFar A x y
    · exact Or.inl h
    · right
      have ⟨hne,hnQ⟩:x≠y∧¬Q x y:=by simpa [F,partnerComplement] using hf
      have ha:A x y=false:=by cases hA:A x y <;> simp_all
      refine ⟨hne,ha,?_⟩
      have hnot:x∉farSet A y:=by
        intro hx
        exact h ((finiteFar_symm A hs x y).mpr (mem_filter.mp hx).2)
      have hfy:F y x=true:=by rw [hsF]; exact hf
      have hsub:insert x (farSet A y)⊆nbr F y:=insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hfy⟩,hFar y⟩
      have hh:=card_le_card hsub
      rw [card_insert_of_notMem hnot,hdegree] at hh
      omega
  have hh:=card_le_card hP
  rw [hdegree] at hh
  exact hh
#print axioms localTwoFactorConditions_necessary
end ShapeReduction
