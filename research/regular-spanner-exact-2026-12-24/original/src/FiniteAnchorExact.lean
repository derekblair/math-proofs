import AnchorTemplateBudget
open Finset Classical GraphClassRows WindowStructure SeedTwoHub
namespace ShapeReduction
variable {n:ℕ}
theorem finite_anchor_candidate_exact (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
 (hn:n=k+3) (hn8:8≤n)
 (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
 (hAQ:∀ x y,A x y=true→Q x y) (hQs:∀ x y,Q x y↔Q y x)
 (hQd:∀ x,(univ.filter (Q x)).card=k) (hQl:∀ x,¬Q x x)
 (hCov:∀ x y,Q x y→stripNear A univ x y)
 (he:(edgeSet A).card+7≤2*n) :
 ∃ a b r c:ℕ, ∃ E:Finset (Fin n×Fin n), a≤b ∧ 1≤r ∧ r≤2 ∧ 1≤c ∧ c≤r ∧
 a+r≥3 ∧ b+r≥3 ∧ a+b+r+c+2=n ∧ E⊆anchorRestEdges n ∧
 E.card+n+c=(edgeSet A).card+r+2 ∧ E.card≤n-5+r-c ∧ localTwoFactorConditions (anchorA a b r E) := by
  classical
  let B:=partnerComplement Q
  let G:=cg A hs hl
  let F:=cg B (partnerComplement_symm Q hQs) (partnerComplement_loop Q)
  have hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w:=by
    intro v w hvw hf
    have hq:Q v w:=by
      change ¬partnerComplement Q v w=true at hf
      simpa [partnerComplement,hvw] using hf
    rcases hCov v w hq with h|h|⟨z,_,h1,h2⟩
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
    rw [cg_degree_eq,partnerComplement_degree Q (d:=2) (by omega) hQd hQl]
  have heG:G.edgeFinset.card+7≤2*Fintype.card (Fin n):=by
    change (cg A hs hl).edgeFinset.card+7≤2*Fintype.card (Fin n)
    rw [Fintype.card_fin,cg_edge_card_eq]
    exact he
  have hnG:8≤Fintype.card (Fin n):=by simpa using hn8
  obtain ⟨v,a,b,hab,hv,hab0,hR⟩:=(SeedBall.twoFactor_below_bound_shape G F hnG hseed hdis hD heG).2
  have hsort:∃ v a b:Fin n,a≠b ∧ G.neighborFinset v={a,b} ∧ ¬G.Adj a b ∧
      residual G a b⊆F.neighborFinset v ∧ (wing G a b).card≤(wing G b a).card:=by
    by_cases h:(wing G a b).card≤(wing G b a).card
    · exact ⟨v,a,b,hab,hv,hab0,hR,h⟩
    · have hsR:residual G b a=residual G a b:=by ext x; simp [SeedTwoHub.residual,SeedTwoHub.outside,and_comm,or_comm]
      exact ⟨v,b,a,hab.symm,hv.trans (pair_comm _ _),fun h=>hab0 h.symm,by rw [hsR]; exact hR,by omega⟩
  obtain ⟨v,a,b,hab,hv,hab0,hR,habCard⟩:=hsort
  let α:=(wing G a b).card
  let β:=(wing G b a).card
  let r:=(residual G a b).card
  let c:=(common G a b).card
  have hpos:=twoFactor_residual_nonempty G F hnG hseed hdis hD heG a b hab
  have hR2:=card_le_card hR
  rw [F.card_neighborFinset_eq_degree,hD] at hR2
  have hCr:=twoFactor_residual_controls_common G F hnG hseed hdis hD heG a b hab
  have hvA:G.Adj v a:=(G.mem_neighborFinset v a).mp (by rw [hv]; simp)
  have hvB:G.Adj v b:=(G.mem_neighborFinset v b).mp (by rw [hv]; simp)
  have hvC:v∈common G a b:=mem_inter.mpr ⟨mem_erase.mpr ⟨hvB.ne,(G.mem_neighborFinset a v).mpr hvA.symm⟩,mem_erase.mpr ⟨hvA.ne,(G.mem_neighborFinset b v).mpr hvB.symm⟩⟩
  have hc:1≤c:=card_pos.mpr ⟨v,hvC⟩
  have hcap:=SeedBall.twoFactor_delete_connected_degree_cap G F hnG hseed hdis hD heG
  have hA:=wing_residual_card_lower G 3 a b hab (by have :=hcap b; omega)
  have hB:=wing_residual_card_lower G 3 b a hab.symm (by have :=hcap a; omega)
  have huA:=card_union_le (wing G a b) (residual G a b)
  have huB:=card_union_le (wing G b a) (residual G b a)
  have hsR:residual G b a=residual G a b:=by ext x; simp [SeedTwoHub.residual,SeedTwoHub.outside,and_comm,or_comm]
  rw [hsR] at hB huB
  have hp:=anchor_partition_count G a b hab
  obtain ⟨e,E,hcount,hE,hEq⟩:=anchor_template_budget A hs hl v a b hab hab0 hv
  obtain ⟨hss,hll,hqss,hqll,hqdd,haq,hcov,_⟩:=relabel_seed A Q e hs hl hQs hQl hQd hAQ hCov rfl
  have hloc:=localTwoFactorConditions_necessary (relabelAdj A e) (relabelRel Q e) hn hss haq hqss hqdd hqll hcov
  rw [hEq] at hloc
  change E.card+n+c=(edgeSet A).card+r+2 at hcount
  change α+β+c+r+2=n at hp
  change 0<r at hpos
  change r≤2 at hR2
  change c+hubEdge G a b≤r at hCr
  change (wing G a b∪residual G a b).card≤α+r at huA
  change (wing G b a∪residual G a b).card≤β+r at huB
  refine ⟨α,β,r,c,E,habCard,by omega,hR2,hc,by omega,by omega,by omega,by omega,hE,hcount,by omega,hloc⟩
#print axioms finite_anchor_candidate_exact
end ShapeReduction
