import AllOrderBridge
import TwoFactorAllLarge
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
variable {n:ℕ}
theorem original_twoFactor_large_lower (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:12≤k) (hn:n=k+1+2)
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
  have hlo:=SeedTwoHub.twoFactor_all_large_orders G F (by rw [Fintype.card_fin]; omega) hseed hdis hD
  rw [Fintype.card_fin] at hlo
  change 2*n≤(cg A hs hl).edgeFinset.card+6 at hlo
  rw [cg_edge_card_eq] at hlo
  exact hlo
#print axioms original_twoFactor_large_lower
end
end ShapeReduction
