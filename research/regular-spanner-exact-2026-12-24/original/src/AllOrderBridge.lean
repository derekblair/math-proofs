import GlobalRigidityCost
import AllOrderSeed
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
variable {n:ℕ}
instance cgAdjDecidable (A:Fin n→Fin n→Bool) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false) :
    DecidableRel (cg A hs hl).Adj := fun x y=>inferInstanceAs (Decidable (A x y=true))
theorem cg_degree_eq (A:Fin n→Fin n→Bool) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false) (x:Fin n) :
    (cg A hs hl).degree x=GraphClassRows.d A x := by
  rw [←SimpleGraph.card_neighborFinset_eq_degree,←nbr_card]
  congr 1
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  simp [nbr,cg]
theorem cg_edge_card_eq (A:Fin n→Fin n→Bool) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false) :
    (cg A hs hl).edgeFinset.card=(edgeSet A).card := by
  have h1:=(cg A hs hl).sum_degrees_eq_twice_card_edges
  simp_rw [cg_degree_eq A hs hl] at h1
  rw [degreeSumEdges A hs hl] at h1
  omega
theorem original_allOrder_lower (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k d:ℕ}
    (hd:1≤d) (hn:n=k+1+d)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) :
    2*n≤(edgeSet A).card+max (d+5) (2*d+2) := by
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
  have hD:∀ v,F.degree v=d:=by
    intro v
    change (cg B _ _).degree v=d
    rw [cg_degree_eq,partnerComplement_degree Q hn hQdeg hQloop]
  have hlo:=SeedBall.allOrderSeedBound G F d hd hseed hdis (fun v=>le_of_eq (hD v)) (fun v=>by have :=hD v; omega)
  rw [Fintype.card_fin] at hlo
  change 2*n≤(cg A hs hl).edgeFinset.card+max (d+5) (2*d+2) at hlo
  rw [cg_edge_card_eq] at hlo
  exact hlo
#print axioms original_allOrder_lower
end
end ShapeReduction
