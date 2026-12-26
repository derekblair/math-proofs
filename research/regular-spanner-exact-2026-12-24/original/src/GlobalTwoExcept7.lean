import AllOrderBridge
import FiniteNine
import TwoFactorGe11
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
variable {n:ℕ}
theorem original_twoFactor_ge11_lower (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:8≤k) (hn:n=k+1+2)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) :
    2*n≤(edgeSet A).card+6 := by
  let B:=partnerComplement Q
  let G:=cg A hs hl
  let F:=cg B (partnerComplement_symm Q hQsym) (partnerComplement_loop Q)
  have hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w:=by
    intro v w hvw hf
    have hq:Q v w:=by
      change ¬partnerComplement Q v w=true at hf
      simpa [partnerComplement,hvw] using hf
    rcases hcover v w hq with h|h|⟨z,_,h1,h2⟩
    · exact (hvw h).elim
    · exact Or.inl h
    · exact Or.inr ⟨z,h1,h2⟩
  have hdis:∀ v w,F.Adj v w→¬G.Adj v w:=by
    intro v w hf hg
    have h:=partnerComplement_disjoint A Q hAQ v w hg
    change partnerComplement Q v w=true at hf
    rw [h] at hf
    contradiction
  have hD:∀ v,F.degree v=2:=by
    intro v
    change (cg B _ _).degree v=2
    rw [cg_degree_eq,partnerComplement_degree Q hn hQdeg hQloop]
  have hlo:=SeedTwoHub.twoFactor_all_orders_ge11 G F (by rw [Fintype.card_fin]; omega) hseed hdis hD
  rw [Fintype.card_fin] at hlo
  change 2*n≤(cg A hs hl).edgeFinset.card+6 at hlo
  rw [cg_edge_card_eq] at hlo
  exact hlo
theorem original_twoFactor_except7_lower (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:5≤k) (hk7:k≠7) (hn:n=k+1+2)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) : 2*n≤(edgeSet A).card+6 := by
  by_cases h5:k=5
  · subst k
    have hn':n=8:=by omega
    subst n
    have h:=original_twoFactor_eight_lower A Q hs hl hAQ hQsym hQdeg hQloop hcover
    omega
  by_cases h6:k=6
  · subst k
    have hn':n=9:=by omega
    subst n
    have h:=original_twoFactor_nine_lower A Q hs hl hAQ hQsym hQdeg hQloop hcover
    omega
  exact original_twoFactor_ge11_lower A Q (by omega) hn hs hl hAQ hQsym hQdeg hQloop hcover
theorem original_global_two_residue_except7 (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k q:ℕ}
    (hk:5≤k) (hk7:k≠7) (hn:n=q*(k+1)+2)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) :
    n+(k-2)≤(edgeSet A).card+q := by
  have horder:∀ m e:ℕ,m=k+1+2→GoodSeed k m e→2*m≤e+6 := by
    intro m e hm h
    obtain ⟨B,P,hsB,hlB,hPs,hPl,hPd,hBP,hPc,he⟩:=h
    have hlo:=original_twoFactor_except7_lower B P hk hk7 hm hsB hlB hBP hPs hPd hPl hPc
    rw [he] at hlo
    exact hlo
  exact original_global_two_residue_strong_aux A Q hk hn horder hs hl hAQ hQsym hQdeg hQloop hcover
#print axioms original_twoFactor_ge11_lower
#print axioms original_global_two_residue_except7
end
end ShapeReduction
