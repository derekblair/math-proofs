import TwoFactorShape
open scoped BigOperators
namespace SeedBall
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_delete_connected_degree_cap (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:8≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2)
    (he:G.edgeFinset.card+7≤2*Fintype.card V) :
    ∀ a, G.degree a+5≤Fintype.card V := by
  classical
  have hmin:∀ v,2≤G.degree v:=fun v=>((twoFactor_below_bound_shape G F hn hseed hdis hf he).1 v).1
  intro a
  let H:=G.deleteIncidenceSet a
  have hpos:0<(F.neighborFinset a).card:=by rw [F.card_neighborFinset_eq_degree,hf]; decide
  obtain ⟨x,hx⟩:=card_pos.mp hpos
  have hxa:F.Adj x a:=((F.mem_neighborFinset a x).mp hx).symm
  have hxne:x≠a:=hxa.ne
  have hxadj:¬G.Adj x a:=hdis x a hxa
  let C:=H.connectedComponentMk x
  have hxmem:x∈C.supp:=rfl
  have hfar:∀ w,w≠a→w∉C.supp→F.Adj x w:=by
    intro w hwa hw
    by_contra hnot
    have hxw:x≠w:=fun h=>hw (h ▸ hxmem)
    rcases hseed x w hxw hnot with h|⟨z,h1,h2⟩
    · have hH:H.Adj x w:=SimpleGraph.deleteIncidenceSet_adj.mpr ⟨h,hxne,hwa⟩
      exact hw ((C.mem_supp_congr_adj hH).mp hxmem)
    · have hz:z≠a:=fun h=>hxadj (h ▸ h1)
      have hH1:H.Adj x z:=SimpleGraph.deleteIncidenceSet_adj.mpr ⟨h1,hxne,hz⟩
      have hH2:H.Adj z w:=SimpleGraph.deleteIncidenceSet_adj.mpr ⟨h2,hz,hwa⟩
      exact hw ((C.mem_supp_congr_adj hH2).mp ((C.mem_supp_congr_adj hH1).mp hxmem))
  have hreach:∀ w,w≠a→w∈C.supp:=by
    intro w hwa
    by_contra hw
    have hfw:=hfar w hwa hw
    have hsub:G.neighborFinset w⊆{a}:=by
      intro z hz
      have hwz:G.Adj w z:=(G.mem_neighborFinset w z).mp hz
      by_contra hznot
      have hza:z≠a:=by simpa using hznot
      have hH:H.Adj w z:=SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hwz,hwa,hza⟩
      have hzC:z∉C.supp:=fun hh=>hw ((C.mem_supp_congr_adj hH).mpr hh)
      have hfz:=hfar z hza hzC
      have hT:({a,w,z}:Finset V)⊆F.neighborFinset x:=by
        intro y hy
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl|rfl|rfl
        · exact (F.mem_neighborFinset _ _).mpr hxa
        · exact (F.mem_neighborFinset _ _).mpr hfw
        · exact (F.mem_neighborFinset _ _).mpr hfz
      have hh:=card_le_card hT
      rw [card_insert_of_notMem (by simp [Ne.symm hwa,Ne.symm hza]),card_pair hwz.ne,F.card_neighborFinset_eq_degree,hf] at hh
      omega
    have hh:=card_le_card hsub
    rw [G.card_neighborFinset_eq_degree,card_singleton] at hh
    have hm:=hmin w
    omega
  have hcover:(univ:Finset V)⊆C.supp.toFinset∪{a}:=by
    intro w _
    by_cases hw:w=a
    · simp [hw]
    · exact mem_union_left _ (Set.mem_toFinset.mpr (hreach w hw))
  have hcard:=card_le_card hcover
  have hUnion:=card_union_le C.supp.toFinset ({a}:Finset V)
  rw [card_univ] at hcard
  rw [card_singleton] at hUnion
  have hC:C.supp.toFinset.card≤H.edgeFinset.card+1:=by
    have hc:=C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    let emb:(H.induce C.supp).edgeSet ↪ H.edgeSet:=(SimpleGraph.Embedding.induce (G:=H) C.supp).mapEdgeSet
    have hed:Nat.card (H.induce C.supp).edgeSet≤Nat.card H.edgeSet:=Nat.card_le_card_of_injective emb emb.injective
    calc
      C.supp.toFinset.card=Nat.card C.supp:=by rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card']
      _≤Nat.card (H.induce C.supp).edgeSet+1:=hc
      _≤Nat.card H.edgeSet+1:=by omega
      _=H.edgeFinset.card+1:=by rw [Nat.card_eq_fintype_card,H.card_edgeSet]
  have hdelete:H.edgeFinset.card=G.edgeFinset.card-G.degree a:=G.card_edgeFinset_deleteIncidenceSet a
  have hd:=G.degree_le_card_edgeFinset a
  omega
#print axioms twoFactor_delete_connected_degree_cap
end SeedBall
