import CommonOneAdjacentFinal
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_all_orders_ge11 (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
 (hn:11≤Fintype.card V)
 (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
 (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
 (hf:∀ v,F.degree v=2) : 2*Fintype.card V≤G.edgeFinset.card+6 := by
  classical
  by_contra! h
  have he:G.edgeFinset.card+7≤2*Fintype.card V:=by omega
  obtain ⟨v,a,b,hab,hv,hab0,hR⟩:=(SeedBall.twoFactor_below_bound_shape G F (by omega) hseed hdis hf he).2
  obtain ⟨hR2,hC2,_,_,_,_,_,_⟩:=twoFactor_anchor_tree_general G F (by omega) hseed hdis hf he v a b hab hv hab0 hR
  have hva:G.Adj v a:=(G.mem_neighborFinset _ _).mp (by rw [hv]; simp)
  have hvb:G.Adj v b:=(G.mem_neighborFinset _ _).mp (by rw [hv]; simp)
  have hvC:v∈common G a b:=mem_inter.mpr ⟨mem_erase.mpr ⟨hvb.ne,(G.mem_neighborFinset a v).mpr hva.symm⟩,mem_erase.mpr ⟨hva.ne,(G.mem_neighborFinset b v).mpr hvb.symm⟩⟩
  have hCpos:0<(common G a b).card:=card_pos.mpr ⟨v,hvC⟩
  by_cases hC:(common G a b).card=2
  · have hh:=twoFactor_common_two_order G F (by omega) hseed hdis hf he v a b hab hv hab0 hR hC
    omega
  have hC1:(common G a b).card=1:=by omega
  obtain ⟨r,s,hrs,hrset⟩:=card_eq_two.mp hR2
  have htypes:∀ x∈residual G a b,∀ y∈residual G a b,x≠y→(x=r∧y=s)∨(x=s∧y=r):=by
    intro x hx y hy hxy
    rw [hrset] at hx hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp_all
  by_cases hadj:G.Adj r s
  · have hAdj:∀ x∈residual G a b,∀ y∈residual G a b,x≠y→G.Adj x y:=by
      intro x hx y hy hxy
      rcases htypes x hx y hy hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hadj
      · exact hadj.symm
    have hh:=twoFactor_common_one_adjacent_final G F (by omega) hseed hdis hf he a b v hab hab0 hv hC1 hR hAdj
    omega
  by_cases hmid:∃ w,G.Adj r w∧G.Adj w s
  · obtain ⟨w,hrw,hws⟩:=hmid
    exact twoFactor_common_one_mid_impossible G F (by omega) hseed hdis hf he v a b r s w hab hv hab0 hR hrset hrs hC1 hrw hws.symm
  · have hfar:∀ x∈residual G a b,∀ y∈residual G a b,x≠y→¬G.Adj x y∧¬∃ z,G.Adj x z∧G.Adj z y:=by
      intro x hx y hy hxy
      rcases htypes x hx y hy hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hadj,hmid⟩
      · exact ⟨fun h=>hadj h.symm,fun ⟨z,h1,h2⟩=>hmid ⟨z,h2.symm,h1.symm⟩⟩
    exact twoFactor_far_roots_impossible G F (by omega) hseed hdis hf he v a b hab hv hab0 hR hfar
#print axioms twoFactor_all_orders_ge11
end SeedTwoHub
