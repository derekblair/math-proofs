import CommonTwoAdjacent
open scoped BigOperators
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_common_two_order (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
 (hn:8≤Fintype.card V)
 (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
 (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
 (hf:∀ v,F.degree v=2)
 (he:G.edgeFinset.card+7≤2*Fintype.card V)
 (v a b:V) (hab:a≠b) (hv:G.neighborFinset v={a,b}) (hab0:¬G.Adj a b)
 (hR:residual G a b⊆F.neighborFinset v)
 (hC2:(common G a b).card=2) : Fintype.card V≤10 := by
  classical
  obtain ⟨hR2,_,_,hPure,r,hr,hT0,hM⟩:=twoFactor_anchor_tree_general G F hn hseed hdis hf he v a b hab hv hab0 hR
  let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
  let M:=H.connectedComponentMk r
  let T:=H.induce M.supp
  have hT:T.IsTree:=hT0
  obtain ⟨u,s,hus,hrs⟩:=card_eq_two.mp hR2
  have hrus:r=u∨r=s:=by rw [hrs] at hr; simpa using hr
  obtain ⟨s,hrs,hrsne⟩ : ∃ s:V,residual G a b={r,s} ∧ r≠s := by
    rcases hrus with rfl|rfl
    · exact ⟨s,hrs,hus⟩
    · exact ⟨u,hrs.trans (pair_comm _ _),hus.symm⟩
  have hs:s∈residual G a b:=by rw [hrs]; simp
  obtain ⟨hra,hrb,hrA,hrB⟩:=residual_mem G a b r hr
  obtain ⟨hsa,hsb,hsA,hsB⟩:=residual_mem G a b s hs
  by_cases hAdj:G.Adj r s
  · apply twoFactor_common_two_adjacent G F hn hseed hdis hf he a b v hab hab0 hv hC2 hR
    intro x hx y hy hxy
    rw [hrs,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (hxy rfl).elim
    · exact hAdj
    · exact hAdj.symm
    · exact (hxy rfl).elim
  exfalso
  have full (z:V) (hz: z∈residual G a b):F.neighborFinset z=common G a b:=by
    obtain ⟨hza,hzb,hzA,hzB⟩:=residual_mem G a b z hz
    have hsub:common G a b⊆F.neighborFinset z:=by
      intro x hx
      have hPx:=hPure x hx
      have hzx:z≠x:=by
        intro h
        have ha:G.Adj x a:=(G.mem_neighborFinset _ _).mp (by rw [hPx]; simp)
        exact hzA (h ▸ ha)
      apply (F.mem_neighborFinset _ _).mpr
      by_contra hnF
      rcases hseed z x hzx hnF with h|⟨w,h1,h2⟩
      · have hm:z∈G.neighborFinset x:=(G.mem_neighborFinset _ _).mpr h.symm
        rw [hPx,mem_insert,mem_singleton] at hm
        exact hm.elim hza hzb
      · have hm:w∈G.neighborFinset x:=(G.mem_neighborFinset _ _).mpr h2.symm
        rw [hPx,mem_insert,mem_singleton] at hm
        rcases hm with rfl|rfl
        · exact hzA h1
        · exact hzB h1
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [F.card_neighborFinset_eq_degree,hf]
    exact hC2.ge
  have hna:¬F.Adj r a:=by
    intro h
    have hm:a∈F.neighborFinset r:=(F.mem_neighborFinset _ _).mpr h
    rw [full r hr] at hm
    have hh:=hubNeighbors_subset G a b (mem_inter.mp hm).1
    simp [outside] at hh
  have hnb:¬F.Adj r b:=by
    intro h
    have hm:b∈F.neighborFinset r:=(F.mem_neighborFinset _ _).mpr h
    rw [full r hr] at hm
    have hh:=hubNeighbors_subset G a b (mem_inter.mp hm).1
    simp [outside] at hh
  obtain ⟨⟨x,hx,hRx⟩,y,hy,hRy⟩:=full_residual_wings G F hseed a b r hr hna hnb hPure
  have hMmem (z:V) (hza:z≠a) (hzb:z≠b) (hzC:z∉common G a b):z∈M.supp:=by
    apply Set.mem_toFinset.mp
    rw [show M.supp.toFinset=outside a b\common G a b from hM]
    exact mem_sdiff.mpr ⟨by simp [outside,hza,hzb],hzC⟩
  obtain ⟨hxa,hxb,hxA,hxB⟩:=wing_mem G a b x hx
  obtain ⟨hyb,hya,hyB,hyA⟩:=wing_mem G b a y hy
  have hxM:x∈M.supp:=hMmem x hxa hxb (fun h=>hxB ((G.mem_neighborFinset b x).mp (mem_erase.mp (mem_inter.mp h).2).2).symm)
  have hyM:y∈M.supp:=hMmem y hya hyb (fun h=>hyA ((G.mem_neighborFinset a y).mp (mem_erase.mp (mem_inter.mp h).1).2).symm)
  have hsM:s∈M.supp:=hMmem s hsa hsb (fun h=>hsA ((G.mem_neighborFinset a s).mp (mem_erase.mp (mem_inter.mp h).1).2).symm)
  let p:M.supp:=⟨r,rfl⟩
  let q:M.supp:=⟨s,hsM⟩
  let X:M.supp:=⟨x,hxM⟩
  let Y:M.supp:=⟨y,hyM⟩
  have HAdj:∀ {z w:V},G.Adj z w→z≠a→z≠b→w≠a→w≠b→H.Adj z w:=by
    intro z w h hza hzb hwa hwb
    exact SimpleGraph.deleteIncidenceSet_adj.mpr ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨h,hza,hwa⟩,hzb,hwb⟩
  have hpx:T.Adj p X:=HAdj hRx hra hrb hxa hxb
  have hpy:T.Adj p Y:=HAdj hRy hra hrb hya hyb
  have hdist:2≤T.dist p q:=by
    have hpos:=hT.connected.pos_dist_of_ne (show p≠q from fun h=>hrsne (congrArg Subtype.val h))
    have hn1:T.dist p q≠1:=by
      intro h
      have hadj:T.Adj p q:=SimpleGraph.dist_eq_one_iff_adj.mp h
      exact hAdj (SimpleGraph.deleteIncidenceSet_adj.mp (SimpleGraph.deleteIncidenceSet_adj.mp (show H.Adj r s from hadj)).1).1
    omega
  have hnear (Z:M.supp) (hzA:Z.val≠a) (hzB:Z.val≠b) (hzs:Z.val≠s):T.dist q Z≤2:=by
    have hnF:¬F.Adj s Z.val:=by
      intro h
      have hm:Z.val∈F.neighborFinset s:=(F.mem_neighborFinset _ _).mpr h
      rw [full s hs] at hm
      have hmem:Z.val∈M.supp:=Z.property
      have hmem':Z.val∈M.supp.toFinset:=Set.mem_toFinset.mpr hmem
      rw [show M.supp.toFinset=outside a b\common G a b from hM] at hmem'
      exact (mem_sdiff.mp hmem').2 hm
    rcases hseed s Z.val hzs.symm hnF with h|⟨w,h1,h2⟩
    · have hh:T.Adj q Z:=HAdj h hsa hsb hzA hzB
      have hd:=SimpleGraph.dist_eq_one_iff_adj.mpr hh
      omega
    · have hwa:w≠a:=fun h=>hsA (h ▸ h1)
      have hwb:w≠b:=fun h=>hsB (h ▸ h1)
      have hh1:=HAdj h1 hsa hsb hwa hwb
      have hh2:=HAdj h2 hwa hwb hzA hzB
      let W:M.supp:=⟨w,(M.mem_supp_congr_adj hh1).mp q.property⟩
      have t1:T.Adj q W:=hh1
      have t2:T.Adj W Z:=hh2
      have hd:=T.dist_le (SimpleGraph.Walk.cons t1 (SimpleGraph.Walk.cons t2 SimpleGraph.Walk.nil))
      simpa using hd
  have hxN:=hnear X hxa hxb (fun h=>hsA (h ▸ hxA))
  have hyN:=hnear Y hya hyb (fun h=>hsB (h ▸ hyB))
  rw [SimpleGraph.dist_comm (u:=p) (v:=q)] at hdist
  have hxD:=hT.dist_eq_dist_add_one_of_adj q hpx
  have hyD:=hT.dist_eq_dist_add_one_of_adj q hpy
  have hEq:=SeedTree.unique_closer_neighbor T hT q p X Y hpx.symm hpy.symm (by omega) (by omega)
  have hxy:x=y:=congrArg Subtype.val hEq
  exact hxB (hxy ▸ hyB)
#print axioms twoFactor_common_two_order
end SeedTwoHub
