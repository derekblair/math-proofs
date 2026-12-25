import FiniteNine
open scoped BigOperators
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_anchor_tree_general (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
 (hn:8≤Fintype.card V)
 (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
 (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
 (hf:∀ v,F.degree v=2)
 (he:G.edgeFinset.card+7≤2*Fintype.card V)
 (v a b:V) (hab:a≠b) (hv:G.neighborFinset v={a,b}) (hab0:¬G.Adj a b)
 (hR:residual G a b⊆F.neighborFinset v) :
 let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
 (residual G a b).card=2 ∧ (common G a b).card≤2 ∧ G.edgeFinset.card+7=2*Fintype.card V ∧
 (∀ x∈common G a b,G.neighborFinset x={a,b}) ∧
 ∃ r∈residual G a b, (H.induce (H.connectedComponentMk r).supp).IsTree ∧
 (H.connectedComponentMk r).supp.toFinset=outside a b\common G a b := by
  classical
  dsimp only
  let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
  obtain ⟨r,hr⟩:=card_pos.mp (twoFactor_residual_nonempty G F hn hseed hdis hf he a b hab)
  let M:=H.connectedComponentMk r
  let S:=M.supp.toFinset
  let W:=outside a b\S
  obtain ⟨hra,hrb,hrNa,hrNb⟩:=residual_mem G a b r hr
  have hA:G.Adj v a:=(G.mem_neighborFinset v a).mp (by rw [hv]; simp)
  have hB:G.Adj v b:=(G.mem_neighborFinset v b).mp (by rw [hv]; simp)
  have hvr:v≠r:=fun h=>hrNa (h ▸ hA)
  have hIsoA:H.neighborSet a=∅:=by ext x; simp [H,SimpleGraph.deleteIncidenceSet_adj]
  have hIsoB:H.neighborSet b=∅:=by ext x; simp [H,SimpleGraph.deleteIncidenceSet_adj]
  have hIsoV:H.neighborSet v=∅:=by
    ext x
    constructor
    · intro hx
      have hh:=SimpleGraph.deleteIncidenceSet_adj.mp hx
      have hh':=SimpleGraph.deleteIncidenceSet_adj.mp hh.1
      have hm: x∈G.neighborFinset v:=(G.mem_neighborFinset v x).2 hh'.1
      rw [hv,mem_insert,mem_singleton] at hm
      exact (hm.elim hh'.2.2 hh.2.2).elim
    · simp
  have hSa:a∉S:=by
    intro h
    have hm:a∈M.supp:=Set.mem_toFinset.mp h
    have hc:H.connectedComponentMk a=H.connectedComponentMk r:=hm
    exact (SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hra.symm hIsoA) (SimpleGraph.ConnectedComponent.exact hc)
  have hSb:b∉S:=by
    intro h
    have hm:b∈M.supp:=Set.mem_toFinset.mp h
    have hc:H.connectedComponentMk b=H.connectedComponentMk r:=hm
    exact (SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hrb.symm hIsoB) (SimpleGraph.ConnectedComponent.exact hc)
  have hvW:v∈W:=by
    refine mem_sdiff.mpr ⟨by simp [outside,hA.ne,hB.ne],?_⟩
    intro h
    have hm:v∈M.supp:=Set.mem_toFinset.mp h
    have hc:H.connectedComponentMk v=H.connectedComponentMk r:=hm
    exact (SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hvr hIsoV) (SimpleGraph.ConnectedComponent.exact hc)
  have hS:S⊆outside a b:=by
    intro x hx
    simp [outside,show x≠a from fun h=>hSa (h ▸ hx),show x≠b from fun h=>hSb (h ▸ hx)]
  have hWF:W⊆F.neighborFinset r:=by
    intro x hx
    have ho: x∈outside a b:=(mem_sdiff.mp hx).1
    have hxA:x≠a:=(mem_erase.mp (mem_erase.mp ho).2).1
    have hxB:x≠b:=(mem_erase.mp ho).1
    have hxM:H.connectedComponentMk r≠H.connectedComponentMk x:=fun h=>(mem_sdiff.mp hx).2 (Set.mem_toFinset.mpr h.symm)
    exact (F.mem_neighborFinset r x).2 (residual_far G F hseed a b r x hr hxA hxB hxM)
  have hW2:=card_le_card hWF
  rw [F.card_neighborFinset_eq_degree,hf] at hW2
  have hWno:∀ x∈W,∀ y,¬H.Adj x y:=by
    intro x hx y hxy
    have hxv:x≠v:=fun h=>by have hh:y∈H.neighborSet v:=h ▸ hxy; rw [hIsoV] at hh; exact hh
    have hyv:y≠v:=fun h=>by have hh:x∈H.neighborSet v:=h ▸ hxy.symm; rw [hIsoV] at hh; exact hh
    have hh:=SimpleGraph.deleteIncidenceSet_adj.mp hxy
    have hh':=SimpleGraph.deleteIncidenceSet_adj.mp hh.1
    have hyS:y∉S:=by
      intro hy
      have hm:y∈M.supp:=Set.mem_toFinset.mp hy
      have hc:H.connectedComponentMk y=H.connectedComponentMk r:=hm
      exact (mem_sdiff.mp hx).2 (Set.mem_toFinset.mpr ((SimpleGraph.ConnectedComponent.sound hxy.reachable).trans hc))
    have hy: y∈W:=mem_sdiff.mpr ⟨by simp [outside,hh'.2.2,hh.2.2],hyS⟩
    have hsub:({v,x,y}:Finset V)⊆W:=by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact hvW
      · exact hx
      · exact hy
    have hh:=card_le_card hsub
    rw [card_insert_of_notMem (by simp [Ne.symm hxv,Ne.symm hyv]),card_pair hxy.ne] at hh
    omega
  have hPure:∀ x∈W,G.neighborFinset x={a,b}:=by
    intro x hx
    have hsub:G.neighborFinset x⊆{a,b}:=by
      intro y hy
      by_contra hnot
      have hya:y≠a:=fun h=>hnot (by simp [h])
      have hyb:y≠b:=fun h=>hnot (by simp [h])
      have hxO: x∈outside a b:=(mem_sdiff.mp hx).1
      have hxa:x≠a:=(mem_erase.mp (mem_erase.mp hxO).2).1
      have hxb:x≠b:=(mem_erase.mp hxO).1
      have hh:H.Adj x y:=SimpleGraph.deleteIncidenceSet_adj.mpr ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨(G.mem_neighborFinset x y).1 hy,hxa,hya⟩,hxb,hyb⟩
      exact hWno x hx y hh
    have hmin:=((SeedBall.twoFactor_below_bound_shape G F hn hseed hdis hf he).1 x).1
    apply eq_of_subset_of_card_le hsub
    rw [card_pair hab,G.card_neighborFinset_eq_degree]
    exact hmin
  have hWC:W⊆common G a b:=by
    intro x hx
    have hP:=hPure x hx
    have hxa:G.Adj x a:=(G.mem_neighborFinset x a).mp (by rw [hP]; simp)
    have hxb:G.Adj x b:=(G.mem_neighborFinset x b).mp (by rw [hP]; simp)
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨hxb.ne,(G.mem_neighborFinset a x).mpr hxa.symm⟩,mem_erase.mpr ⟨hxa.ne,(G.mem_neighborFinset b x).mpr hxb.symm⟩⟩
  have hWc:=card_le_card hWC
  have hpart:=card_sdiff_add_card_eq_card hS
  have hOut:=outside_card a b hab
  change W.card+S.card=(outside a b).card at hpart
  have hsupport:H.support⊆M.supp:=by
    intro x hx
    obtain ⟨y,hxy⟩:=H.mem_support.mp hx
    have hh:=SimpleGraph.deleteIncidenceSet_adj.mp hxy
    have hh':=SimpleGraph.deleteIncidenceSet_adj.mp hh.1
    by_contra hnot
    exact hWno x (mem_sdiff.mpr ⟨by simp [outside,hh'.2.1,hh.2.1],by simpa [S] using hnot⟩) y hxy
  have hsame:Nat.card (H.induce M.supp).edgeSet=H.edgeFinset.card:=by
    rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    exact H.card_edgeFinset_induce_of_support_subset hsupport
  have hsize:S.card=Nat.card M.supp:=by rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card']
  have hc:=M.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  change Nat.card M.supp≤Nat.card (H.induce M.supp).edgeSet+1 at hc
  rw [hsame,←hsize] at hc
  have hR2:=card_le_card hR
  rw [F.card_neighborFinset_eq_degree,hf] at hR2
  have hid:=twoHubEdgeIdentity G a b hab
  rw [show hubEdge G a b=0 by simp [hubEdge,hab0],add_zero] at hid
  change G.edgeFinset.card+(residual G a b).card+2=H.edgeFinset.card+Fintype.card V+(common G a b).card at hid
  have hRexact:(residual G a b).card=2:=by omega
  have hWexact:W.card=(common G a b).card:=by omega
  have hWCeq:W=common G a b:=eq_of_subset_of_card_le hWC (by omega)
  have ht:(H.induce M.supp).IsTree:=by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨M.connected_toSimpleGraph,?_⟩
    rw [hsame,←hsize]
    omega
  refine ⟨hRexact,by omega,by omega,?_,r,hr,ht,?_⟩
  · intro x hx
    exact hPure x (hWCeq.symm ▸ hx)
  · change S=outside a b\common G a b
    rw [←hWCeq]
    ext x
    simp only [W,mem_sdiff,not_and,not_not]
    exact ⟨fun h=>⟨hS h,fun _=>h⟩,fun ⟨h1,h2⟩=>h2 h1⟩
#print axioms twoFactor_anchor_tree_general
end SeedTwoHub
