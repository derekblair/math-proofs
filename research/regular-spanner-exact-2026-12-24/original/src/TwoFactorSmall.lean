import TwoFactorTree
open scoped BigOperators
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_residual_controls_common (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:8≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2)
    (he:G.edgeFinset.card+7≤2*Fintype.card V)
    (a b:V) (hab:a≠b) :
    (common G a b).card+hubEdge G a b≤(residual G a b).card := by
  classical
  let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
  obtain ⟨r,hr⟩:=card_pos.mp (twoFactor_residual_nonempty G F hn hseed hdis hf he a b hab)
  let S:=insert a (insert b (insert r (F.neighborFinset r)))
  have hcover:∀ c:H.ConnectedComponent,∃ v∈S,H.connectedComponentMk v=c:=by
    intro c
    by_cases ha:H.connectedComponentMk a=c
    · exact ⟨a,by simp [S],ha⟩
    by_cases hb:H.connectedComponentMk b=c
    · exact ⟨b,by simp [S],hb⟩
    by_cases hr':H.connectedComponentMk r=c
    · exact ⟨r,by simp [S],hr'⟩
    obtain ⟨x,hx⟩:=c.exists_rep
    have hxa:x≠a:=fun h=>ha (h ▸ hx)
    have hxb:x≠b:=fun h=>hb (h ▸ hx)
    have hF:=residual_far G F hseed a b r x hr hxa hxb (fun h=>hr' (h.trans hx))
    have hmem: x∈F.neighborFinset r:=(F.mem_neighborFinset r x).mpr hF
    exact ⟨x,by simp [S,hmem],hx⟩
  have hbound:=SeedComponents.card_le_edges_add_cover H S hcover
  have h1:=card_insert_le a (insert b (insert r (F.neighborFinset r)))
  have h2:=card_insert_le b (insert r (F.neighborFinset r))
  have h3:=card_insert_le r (F.neighborFinset r)
  rw [F.card_neighborFinset_eq_degree,hf] at h3
  change Fintype.card V≤H.edgeFinset.card+(insert a (insert b (insert r (F.neighborFinset r)))).card at hbound
  have hID:=twoHubEdgeIdentity G a b hab
  change G.edgeFinset.card+(residual G a b).card+2=H.edgeFinset.card+Fintype.card V+(common G a b).card+hubEdge G a b at hID
  omega
theorem twoFactor_small_wings_order (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:8≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2)
    (he:G.edgeFinset.card+7≤2*Fintype.card V)
    (a b:V) (hab:a≠b) (hA:(wing G a b).card≤4) (hB:(wing G b a).card≤4) (hR:(residual G a b).card≤2):
    Fintype.card V≤14 := by
  classical
  have hC:=twoFactor_residual_controls_common G F hn hseed hdis hf he a b hab
  let A:=wing G a b
  let B:=wing G b a
  let C:=common G a b
  let R:=residual G a b
  have hcov:(univ:Finset V)⊆insert a (insert b (A∪B∪C∪R)):=by
    intro x _
    by_cases ha:x=a
    · simp [ha]
    by_cases hb:x=b
    · simp [hb]
    rcases outside_partition G a b x ha hb with h|h|h|h
    · simp [A,h]
    · simp [B,h]
    · simp [C,h]
    · simp [R,h]
  have hh:=card_le_card hcov
  rw [card_univ] at hh
  have h1:=card_insert_le a (insert b (A∪B∪C∪R))
  have h2:=card_insert_le b (A∪B∪C∪R)
  have h3:=card_union_le (A∪B∪C) R
  have h4:=card_union_le (A∪B) C
  have h5:=card_union_le A B
  change A.card≤4 at hA
  change B.card≤4 at hB
  change R.card≤2 at hR
  change C.card+hubEdge G a b≤R.card at hC
  omega
#print axioms twoFactor_residual_controls_common
#print axioms twoFactor_small_wings_order
end SeedTwoHub
