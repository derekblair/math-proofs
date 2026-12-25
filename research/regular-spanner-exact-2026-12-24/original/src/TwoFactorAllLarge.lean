import TwoFactorMid
import TwoFactorFar
open scoped BigOperators
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_large_wing_order (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:8≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2)
    (he:G.edgeFinset.card+7≤2*Fintype.card V)
    (a b v:V) (hab:a≠b) (hab0:¬G.Adj a b)
    (hv:G.neighborFinset v={a,b}) (hA:5≤(wing G a b).card)
    (hR:residual G a b⊆F.neighborFinset v) :
    Fintype.card V≤14 := by
  have hc:=card_le_card hR
  rw [F.card_neighborFinset_eq_degree,hf] at hc
  have hR2: (residual G a b).card=2:=(twoFactor_large_wing_component G F hn hseed hdis hf he a b hab hA hc).1
  have hReq:residual G a b=F.neighborFinset v:=eq_of_subset_of_card_le hR (by rw [F.card_neighborFinset_eq_degree,hf,hR2])
  obtain ⟨r,s,hrs,hpair⟩:=card_eq_two.mp hR2
  have htypes:∀ x∈residual G a b,∀ y∈residual G a b,x≠y→(x=r∧y=s)∨(x=s∧y=r):=by
    intro x hx y hy hxy
    rw [hpair] at hx hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp_all
  by_cases hAdj:G.Adj r s
  · apply twoFactor_adjacent_residual_order G F hn hseed hdis hf he a b v hab hab0 hv hA hReq
    intro x hx y hy hxy
    rcases htypes x hx y hy hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hAdj
    · exact hAdj.symm
  · by_cases hMid:∃ z,G.Adj r z∧G.Adj z s
    · apply twoFactor_mid_residual_order G F hn hseed hdis hf he a b v hab hv hA hReq
      intro x hx y hy hxy
      rcases htypes x hx y hy hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hMid
      · obtain ⟨z,h1,h2⟩:=hMid
        exact ⟨z,h2.symm,h1.symm⟩
    · have h:=twoFactor_far_residual_order G F hn hseed hdis hf he a b v hab hv hA hReq (by
        intro x hx y hy hxy
        rcases htypes x hx y hy hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨hAdj,hMid⟩
        · exact ⟨fun h=>hAdj h.symm,fun ⟨z,h1,h2⟩=>hMid ⟨z,h2.symm,h1.symm⟩⟩)
      omega
theorem twoFactor_all_large_orders (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:15≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2) : 2*Fintype.card V≤G.edgeFinset.card+6 := by
  by_contra! h
  have he:G.edgeFinset.card+7≤2*Fintype.card V:=by omega
  obtain ⟨v,a,b,hab,hv,hab0,hR⟩:=(SeedBall.twoFactor_below_bound_shape G F (by omega) hseed hdis hf he).2
  by_cases hA:5≤(wing G a b).card
  · have hh:=twoFactor_large_wing_order G F (by omega) hseed hdis hf he a b v hab hab0 hv hA hR
    omega
  by_cases hB:5≤(wing G b a).card
  · have hsR:residual G b a=residual G a b:=by ext x; simp [residual,outside,and_comm,or_comm]
    have hh:=twoFactor_large_wing_order G F (by omega) hseed hdis hf he b a v hab.symm (fun h=>hab0 h.symm) (hv.trans (pair_comm _ _)) hB (by rw [hsR]; exact hR)
    omega
  · have hc:=card_le_card hR
    rw [F.card_neighborFinset_eq_degree,hf] at hc
    have hh:=twoFactor_small_wings_order G F (by omega) hseed hdis hf he a b hab (by omega) (by omega) hc
    omega
#print axioms twoFactor_all_large_orders
end SeedTwoHub
