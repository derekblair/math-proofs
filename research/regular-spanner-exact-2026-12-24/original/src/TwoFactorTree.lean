import TwoFactorLargePure
open scoped BigOperators
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_large_wing_tree (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:8≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2)
    (he:G.edgeFinset.card+7≤2*Fintype.card V)
    (a b:V) (hab:a≠b) (hA:5≤(wing G a b).card) (hR:(residual G a b).card≤2) :
    let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
    ∃ r∈residual G a b, (H.induce (H.connectedComponentMk r).supp).IsTree ∧
      Nat.card (H.connectedComponentMk r).supp+ (common G a b).card+2=Fintype.card V ∧
      H.edgeFinset.card+ (common G a b).card+3=Fintype.card V := by
  classical
  dsimp only
  let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
  let C:=common G a b
  obtain ⟨hr2,r,hr,hall,hC⟩:=twoFactor_large_wing_component G F hn hseed hdis hf he a b hab hA hR
  have hPure:∀ x∈C,G.neighborFinset x={a,b}:=(twoFactor_large_wing_common_pure G F hn hseed hdis hf he a b hab hA hR).1
  let M:=H.connectedComponentMk r
  have hmem:∀ x,x≠a→x≠b→x∉C→x∈M.supp:=by
    intro x hxa hxb hxC
    change H.connectedComponentMk x=H.connectedComponentMk r
    rcases outside_partition G a b x hxa hxb with hx|hx|hx|hx
    · exact hall x (mem_union_left _ (mem_union_left _ hx))
    · exact hall x (mem_union_left _ (mem_union_right _ hx))
    · exact False.elim (hxC hx)
    · exact hall x (mem_union_right _ hx)
  have hsupport:H.support⊆M.supp:=by
    intro x hx
    obtain ⟨y,hxy⟩:=H.mem_support.mp hx
    have hh:=SimpleGraph.deleteIncidenceSet_adj.mp hxy
    have hh':=SimpleGraph.deleteIncidenceSet_adj.mp hh.1
    have hxC:x∉C:=by
      intro hx
      have hy: y∈G.neighborFinset x:=(G.mem_neighborFinset x y).mpr hh'.1
      rw [hPure x hx] at hy
      simp only [mem_insert,mem_singleton] at hy
      exact hy.elim hh'.2.2 hh.2.2
    exact hmem x hh'.2.1 hh.2.1 hxC
  have hsub:((univ:Finset V)\insert a (insert b C))⊆M.supp.toFinset:=by
    intro x hx
    obtain ⟨_,hx⟩:=mem_sdiff.mp hx
    simp only [mem_insert,not_or] at hx
    exact Set.mem_toFinset.mpr (hmem x hx.1 hx.2.1 hx.2.2)
  have hCard:=card_le_card hsub
  have hCompl:=card_sdiff_add_card_eq_card (subset_univ (insert a (insert b C)))
  rw [card_univ] at hCompl
  have hIns1:=card_insert_le a (insert b C)
  have hIns2:=card_insert_le b C
  have hsize :Fintype.card V≤Nat.card M.supp+C.card+2:=by
    have hCsize:M.supp.toFinset.card=Nat.card M.supp:=by rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card']
    omega
  have hid:=twoHubEdgeIdentity G a b hab
  change G.edgeFinset.card+(residual G a b).card+2=H.edgeFinset.card+Fintype.card V+C.card+hubEdge G a b at hid
  have hEdge:H.edgeFinset.card+C.card+3≤Fintype.card V:=by omega
  have hsame:Nat.card (H.induce M.supp).edgeSet=H.edgeFinset.card:=by
    rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    exact H.card_edgeFinset_induce_of_support_subset hsupport
  have hc:=M.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  change Nat.card M.supp≤Nat.card (H.induce M.supp).edgeSet+1 at hc
  rw [hsame] at hc
  have ht:(H.induce M.supp).IsTree:=by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨M.connected_toSimpleGraph,?_⟩
    rw [hsame]
    omega
  refine ⟨r,hr,ht,?_,?_⟩
  · change Nat.card M.supp+C.card+2=Fintype.card V
    omega
  · change H.edgeFinset.card+C.card+3=Fintype.card V
    omega
#print axioms twoFactor_large_wing_tree
end SeedTwoHub
