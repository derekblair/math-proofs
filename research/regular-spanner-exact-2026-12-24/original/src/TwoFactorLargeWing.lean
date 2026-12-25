import TwoFactorResidual
open scoped BigOperators
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_large_wing_component (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:8≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2)
    (he:G.edgeFinset.card+7≤2*Fintype.card V)
    (a b:V) (hab:a≠b)
    (hA:5≤(wing G a b).card)
    (hR:(residual G a b).card≤2) :
    let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
    (residual G a b).card=2 ∧ ∃ r∈residual G a b,
      (∀ x∈wing G a b∪wing G b a∪residual G a b,H.connectedComponentMk x=H.connectedComponentMk r) ∧
      (∀ x∈common G a b,H.connectedComponentMk x≠H.connectedComponentMk r) := by
  classical
  dsimp only
  let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
  let A:=wing G a b
  let Z:=wing G b a∪residual G a b
  let C:=common G a b
  obtain ⟨r,hr⟩:=card_pos.mp (twoFactor_residual_nonempty G F hn hseed hdis hf he a b hab)
  have hrZ:r∈Z:=mem_union_right _ hr
  have hcap:=SeedBall.twoFactor_delete_connected_degree_cap G F hn hseed hdis hf he
  have hZ:3≤Z.card:=by
    have h:=wing_residual_card_lower G 3 b a hab.symm (by have h':=hcap a; omega)
    have hsR:residual G b a=residual G a b:=by ext w; simp [residual,outside,and_comm,or_comm]
    rw [hsR] at h
    change 3+hubEdge G b a≤Z.card at h
    omega
  have hfar:∀ x∈A,∀ z∈Z,H.connectedComponentMk x≠H.connectedComponentMk z→F.Adj x z:=by
    intro x hx z hz hneq
    rcases mem_union.mp hz with hz|hz
    · exact wing_far G F hseed a b x z hx hz hneq
    · exact (residual_far G F hseed a b z x hz (wing_mem G a b x hx).1 (wing_mem G a b x hx).2.1 hneq.symm).symm
  have hZcomp:∀ z∈Z,H.connectedComponentMk z=H.connectedComponentMk r:=by
    intro z hz
    by_contra hneq
    have hsub:A⊆F.neighborFinset z∪F.neighborFinset r:=by
      intro x hx
      by_cases hh:H.connectedComponentMk x=H.connectedComponentMk z
      · exact mem_union_right _ ((F.mem_neighborFinset r x).mpr (hfar x hx r hrZ (fun he=>hneq (hh.symm.trans he))).symm)
      · exact mem_union_left _ ((F.mem_neighborFinset z x).mpr (hfar x hx z hz hh).symm)
    have hh:=card_le_card hsub
    have hu:=card_union_le (F.neighborFinset z) (F.neighborFinset r)
    rw [F.card_neighborFinset_eq_degree,F.card_neighborFinset_eq_degree,hf,hf] at hu
    change 5≤A.card at hA
    omega
  have hAcomp:∀ x∈A,H.connectedComponentMk x=H.connectedComponentMk r:=by
    intro x hx
    by_contra hneq
    have hh:Z⊆F.neighborFinset x:=by
      intro z hz
      exact (F.mem_neighborFinset x z).mpr (hfar x hx z hz (fun hh=>hneq (hh.trans (hZcomp z hz))))
    have hh':=card_le_card hh
    rw [F.card_neighborFinset_eq_degree,hf] at hh'
    omega
  have hall:∀ x∈A∪Z,H.connectedComponentMk x=H.connectedComponentMk r:=by
    intro x hx
    exact (mem_union.mp hx).elim (hAcomp x) (hZcomp x)
  have hcover:∀ c:H.ConnectedComponent,∃ v∈insert a (insert b (insert r C)),H.connectedComponentMk v=c:=by
    intro c
    obtain ⟨u,hu⟩:=c.exists_rep
    by_cases hua:u=a
    · exact ⟨a,by simp,hua ▸ hu⟩
    by_cases hub:u=b
    · exact ⟨b,by simp,hub ▸ hu⟩
    rcases outside_partition G a b u hua hub with hx|hx|hx|hx
    · exact ⟨r,by simp,(hAcomp u hx).symm.trans hu⟩
    · exact ⟨r,by simp,(hZcomp u (mem_union_left _ hx)).symm.trans hu⟩
    · exact ⟨u,by simp [C,hx],hu⟩
    · exact ⟨r,by simp,(hZcomp u (mem_union_right _ hx)).symm.trans hu⟩
  have hBound:=SeedComponents.card_le_edges_add_cover H _ hcover
  have h1:=card_insert_le a (insert b (insert r C))
  have h2:=card_insert_le b (insert r C)
  have h3:=card_insert_le r C
  have hid:=twoHubEdgeIdentity G a b hab
  change G.edgeFinset.card+(residual G a b).card+2=H.edgeFinset.card+Fintype.card V+C.card+hubEdge G a b at hid
  have hR2:(residual G a b).card=2:=by omega
  refine ⟨hR2,r,hr,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · exact hAcomp x hx
      · exact hZcomp x (mem_union_left _ hx)
    · exact hZcomp x (mem_union_right _ hx)
  · intro x hx hxc
    have hxC:x∈C:=hx
    let S:=insert a (insert b (insert r (C.erase x)))
    have hcover':∀ c:H.ConnectedComponent,∃ v∈S,H.connectedComponentMk v=c:=by
      intro c
      obtain ⟨y,hy,hyc⟩:=hcover c
      by_cases hyx:y=x
      · exact ⟨r,by simp [S],hxc.symm.trans (hyx ▸ hyc)⟩
      · refine ⟨y,?_,hyc⟩
        simp only [mem_insert] at hy
        rcases hy with h|h|h|h
        · simp [S,h]
        · simp [S,h]
        · simp [S,h]
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_erase.mpr ⟨hyx,h⟩))))))
    have hh:=SeedComponents.card_le_edges_add_cover H S hcover'
    have hs1:=card_insert_le a (insert b (insert r (C.erase x)))
    have hs2:=card_insert_le b (insert r (C.erase x))
    have hs3:=card_insert_le r (C.erase x)
    rw [card_erase_of_mem hxC] at hs3
    have hxpos:0<C.card:=card_pos.mpr ⟨x,hxC⟩
    change Fintype.card V≤H.edgeFinset.card+(insert a (insert b (insert r (C.erase x)))).card at hh
    omega
#print axioms twoFactor_large_wing_component
end SeedTwoHub
