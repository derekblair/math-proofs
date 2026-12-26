import TwoFactorLargeWing
open scoped BigOperators
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_large_wing_common_pure (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:8≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2)
    (he:G.edgeFinset.card+7≤2*Fintype.card V)
    (a b:V) (hab:a≠b) (hA:5≤(wing G a b).card) (hR:(residual G a b).card≤2) :
    (∀ x∈common G a b,G.neighborFinset x={a,b}) ∧ (common G a b).card≤2 := by
  classical
  let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
  let C:=common G a b
  obtain ⟨hr2,r,hr,hall,hC⟩:=twoFactor_large_wing_component G F hn hseed hdis hf he a b hab hA hR
  have hcover:∀ c:H.ConnectedComponent,∃ v∈insert a (insert b (insert r C)),H.connectedComponentMk v=c:=by
    intro c
    obtain ⟨u,hu⟩:=c.exists_rep
    by_cases hua:u=a
    · exact ⟨a,by simp,hua ▸ hu⟩
    by_cases hub:u=b
    · exact ⟨b,by simp,hub ▸ hu⟩
    rcases outside_partition G a b u hua hub with hx|hx|hx|hx
    · exact ⟨r,by simp,(hall u (mem_union_left _ (mem_union_left _ hx))).symm.trans hu⟩
    · exact ⟨r,by simp,(hall u (mem_union_left _ (mem_union_right _ hx))).symm.trans hu⟩
    · exact ⟨u,by simp [C,hx],hu⟩
    · exact ⟨r,by simp,(hall u (mem_union_right _ hx)).symm.trans hu⟩
  have hDistinct:∀ x∈C,∀ y∈C,x≠y→H.connectedComponentMk x≠H.connectedComponentMk y:=by
    intro x hx y hy hxy hcomp
    let S:=insert a (insert b (insert r (C.erase x)))
    have hcover':∀ c:H.ConnectedComponent,∃ v∈S,H.connectedComponentMk v=c:=by
      intro c
      obtain ⟨z,hz,hzc⟩:=hcover c
      by_cases hzx:z=x
      · exact ⟨y,by simp [S,hy,hxy.symm],hcomp.symm.trans (hzx ▸ hzc)⟩
      · refine ⟨z,?_,hzc⟩
        simp only [mem_insert] at hz
        rcases hz with h|h|h|h
        · simp [S,h]
        · simp [S,h]
        · simp [S,h]
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_erase.mpr ⟨hzx,h⟩))))))
    have hh:=SeedComponents.card_le_edges_add_cover H S hcover'
    have hs1:=card_insert_le a (insert b (insert r (C.erase x)))
    have hs2:=card_insert_le b (insert r (C.erase x))
    have hs3:=card_insert_le r (C.erase x)
    rw [card_erase_of_mem hx] at hs3
    have hxpos:0<C.card:=card_pos.mpr ⟨x,hx⟩
    have hid:=twoHubEdgeIdentity G a b hab
    change G.edgeFinset.card+(residual G a b).card+2=H.edgeFinset.card+Fintype.card V+C.card+hubEdge G a b at hid
    change Fintype.card V≤H.edgeFinset.card+(insert a (insert b (insert r (C.erase x)))).card at hh
    omega
  have hPure:∀ x∈C,G.neighborFinset x={a,b}:=by
    intro x hx
    have hxa:x≠a:=(mem_erase.mp (mem_erase.mp (hubNeighbors_subset G a b (mem_inter.mp hx).1)).2).1
    have hxb:x≠b:=(mem_erase.mp (hubNeighbors_subset G a b (mem_inter.mp hx).1)).1
    have ha:G.Adj x a:=((G.mem_neighborFinset a x).mp (mem_erase.mp (mem_inter.mp hx).1).2).symm
    have hb:G.Adj x b:=((G.mem_neighborFinset b x).mp (mem_erase.mp (mem_inter.mp hx).2).2).symm
    ext y
    constructor
    · intro hy
      by_contra hnot
      have hya:y≠a:=fun h=>hnot (by simp [h])
      have hyb:y≠b:=fun h=>hnot (by simp [h])
      have hxy:G.Adj x y:=(G.mem_neighborFinset x y).mp hy
      have hh:H.Adj x y:=SimpleGraph.deleteIncidenceSet_adj.mpr ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hxy,hxa,hya⟩,hxb,hyb⟩
      have hcomp:=SimpleGraph.ConnectedComponent.sound hh.reachable
      rcases outside_partition G a b y hya hyb with h|h|h|h
      · exact hC x hx (hcomp.trans (hall y (mem_union_left _ (mem_union_left _ h))))
      · exact hC x hx (hcomp.trans (hall y (mem_union_left _ (mem_union_right _ h))))
      · exact hDistinct x hx y h hxy.ne hcomp
      · exact hC x hx (hcomp.trans (hall y (mem_union_right _ h)))
    · intro hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact (G.mem_neighborFinset _ _).mpr ha
      · exact (G.mem_neighborFinset _ _).mpr hb
  refine ⟨hPure,?_⟩
  have hsub:C⊆(univ:Finset V).filter (fun v=>G.neighborFinset v={a,b}):=by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,hPure x hx⟩
  exact (card_le_card hsub).trans (twoFactor_pure_spokes_cap G F hn hseed hdis hf he a b hab)
#print axioms twoFactor_large_wing_common_pure
end SeedTwoHub
