import FiniteAnchorExact
import FiniteEight
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem pad_to_edge_budget (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k m:ℕ}
 (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
 (hAQ:∀ x y,A x y=true→Q x y) (hQs:∀ x y,Q x y↔Q y x)
 (hQd:∀ x,(univ.filter (Q x)).card=k) (hQl:∀ x,¬Q x x)
 (hCov:∀ x y,Q x y→stripNear A univ x y)
 (he:(edgeSet A).card≤m) (hm:2*m≤n*k) :
 ∃ C:Fin n→Fin n→Bool, (∀ x y,C x y=C y x) ∧ (∀ x,C x x=false) ∧
 (∀ x y,C x y=true→Q x y) ∧ (∀ x y,Q x y→stripNear C univ x y) ∧ (edgeSet C).card=m := by
  classical
  let D:Fin n→Fin n→Bool:=fun x y=>decide (Q x y)
  have hDs:∀ x y,D x y=D y x:=fun x y=>by simp [D,hQs x y]
  have hDl:∀ x,D x x=false:=fun x=>by simp [D,hQl x]
  have hDd:∀ x,GraphClassRows.d D x=k:=by
    intro x
    rw [←nbr_card]
    simpa [nbr,D] using hQd x
  have hsum:=degreeSumEdges D hDs hDl
  simp_rw [hDd] at hsum
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hsumN:n*k=2*(edgeSet D).card:=by exact_mod_cast hsum
  have hsub:edgeSet A⊆edgeSet D:=by
    rintro ⟨x,y⟩ hp
    have h:(x<y∧A x y=true):=(mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _,h.1,by simpa [D] using hAQ x y h.2⟩
  obtain ⟨T,hAT,hTD,hT⟩:=exists_subsuperset_card_eq hsub he (show m≤(edgeSet D).card by omega)
  let C:Fin n→Fin n→Bool:=fun x y=>decide (edgeLabel x y∈T)
  have hCs:∀ x y,C x y=C y x:=by
    intro x y
    have h:edgeLabel x y=edgeLabel y x:=by simp [edgeLabel,min_comm,max_comm]
    unfold C
    rw [h]
  have hCl:∀ x,C x x=false:=by
    intro x
    by_contra! h
    have h':edgeLabel x x∈T:=by simpa [C] using h
    have hh:edgeLabel x x∈edgeSet D:=hTD h'
    exact (by simpa only [hDl, Bool.false_eq_true] using (edgeLabel_mem hDs hDl x x).1 hh)
  have hCq:∀ x y,C x y=true→Q x y:=by
    intro x y h
    have h':edgeLabel x y∈T:=by simpa [C] using h
    have hh:edgeLabel x y∈edgeSet D:=hTD h'
    simpa [D] using (edgeLabel_mem hDs hDl x y).1 hh
  have hAC:∀ x y,A x y=true→C x y=true:=by
    intro x y h
    have hh:=hAT ((edgeLabel_mem hs hl x y).2 h)
    simpa [C] using hh
  have hCcov:∀ x y,Q x y→stripNear C univ x y:=by
    intro x y h
    rcases hCov x y h with h|h|⟨z,hz,h1,h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (hAC _ _ h))
    · exact Or.inr (Or.inr ⟨z,hz,hAC _ _ h1,hAC _ _ h2⟩)
  have hCT:edgeSet C=T:=by
    ext p
    rcases p with ⟨x,y⟩
    constructor
    · intro h
      have hh:(x<y∧C x y=true):=(mem_filter.mp h).2
      simpa [C,edgeLabel,min_eq_left hh.1.le,max_eq_right hh.1.le] using hh.2
    · intro h
      have hh:(x<y∧D x y=true):=(mem_filter.mp (hTD h)).2
      exact mem_filter.mpr ⟨mem_univ _,hh.1,by simpa [C,edgeLabel,min_eq_left hh.1.le,max_eq_right hh.1.le] using h⟩
  exact ⟨C,hCs,hCl,hCq,hCcov,hCT ▸ hT⟩
theorem original_twoFactor_nine_lower (A:Fin 9→Fin 9→Bool) (Q:Fin 9→Fin 9→Prop)
 (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
 (hAQ:∀ x y,A x y=true→Q x y) (hQs:∀ x y,Q x y↔Q y x)
 (hQd:∀ x,(univ.filter (Q x)).card=6) (hQl:∀ x,¬Q x x)
 (hCov:∀ x y,Q x y→stripNear A univ x y) : 12≤(edgeSet A).card := by
  by_contra! h
  obtain ⟨C,hCs,hCl,hCq,hCcov,hC⟩:=pad_to_edge_budget A Q (m:=11) hs hl hAQ hQs hQd hQl hCov (by omega) (by decide)
  obtain ⟨a,b,r,c,E,hab,hr1,hr2,hc1,hcr,ha,hb,hp,hE,hcount,_,hloc⟩:=
    finite_anchor_candidate_exact C Q (k:=6) (by decide) (by decide) hCs hCl hCq hQs hQd hQl hCcov (by omega)
  have hcases:(a=2∧b=3∧r=1∧c=1)∨(a=1∧b=3∧r=2∧c=1)∨(a=2∧b=2∧r=2∧c=1)∨(a=1∧b=2∧r=2∧c=2):=by omega
  rcases hcases with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact anchor9_2311 ⟨E,mem_powersetCard.mpr ⟨hE,by omega⟩⟩ hloc
  · exact anchor9_1321 ⟨E,mem_powersetCard.mpr ⟨hE,by omega⟩⟩ hloc
  · exact anchor9_2221 ⟨E,mem_powersetCard.mpr ⟨hE,by omega⟩⟩ hloc
  · exact anchor9_1222 ⟨E,mem_powersetCard.mpr ⟨hE,by omega⟩⟩ hloc
#print axioms pad_to_edge_budget
#print axioms original_twoFactor_nine_lower
end ShapeReduction
