import AnchorTreeGeneral
open scoped BigOperators
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem full_residual_wings (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
 (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
 (a b r:V) (hr:r∈residual G a b) (hna:¬F.Adj r a) (hnb:¬F.Adj r b)
 (hPure:∀ x∈common G a b,G.neighborFinset x={a,b}) :
 (∃ x∈wing G a b,G.Adj r x) ∧ (∃ x∈wing G b a,G.Adj r x) := by
  obtain ⟨hra,hrb,hrA,hrB⟩:=residual_mem G a b r hr
  have hfind:∀ z,G.Adj r z→G.Adj z a→z∈wing G a b:=by
    intro z hz hza
    have hzb:z≠b:=fun h=>hrB (h ▸ hz)
    have hzne:z≠a:=hza.ne
    have hzA:z∈hubNeighbors G a b:=mem_erase.mpr ⟨hzb,(G.mem_neighborFinset a z).mpr hza.symm⟩
    by_contra hn
    have hzB:z∈hubNeighbors G b a:=by
      by_contra hh
      exact hn (mem_sdiff.mpr ⟨hzA,hh⟩)
    have hp:=hPure z (mem_inter.mpr ⟨hzA,hzB⟩)
    have hh:r∈G.neighborFinset z:=(G.mem_neighborFinset z r).mpr hz.symm
    rw [hp,mem_insert,mem_singleton] at hh
    exact hh.elim hra hrb
  rcases hseed r a hra hna with h|⟨x,hx,hxa⟩
  · exact (hrA h).elim
  rcases hseed r b hrb hnb with h|⟨y,hy,hyb⟩
  · exact (hrB h).elim
  refine ⟨⟨x,hfind x hx hxa,hx⟩,y,?_,hy⟩
  have hya:y≠a:=fun h=>hrA (h ▸ hy)
  have hyB:y∈hubNeighbors G b a:=mem_erase.mpr ⟨hya,(G.mem_neighborFinset b y).mpr hyb.symm⟩
  by_contra hn
  have hyA:y∈hubNeighbors G a b:=by
    by_contra hh
    exact hn (mem_sdiff.mpr ⟨hyB,hh⟩)
  have hp:=hPure y (mem_inter.mpr ⟨hyA,hyB⟩)
  have hh:r∈G.neighborFinset y:=(G.mem_neighborFinset y r).mpr hy.symm
  rw [hp,mem_insert,mem_singleton] at hh
  exact hh.elim hra hrb
theorem twoFactor_far_roots_impossible (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
 (hn:8≤Fintype.card V)
 (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
 (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
 (hf:∀ v,F.degree v=2)
 (he:G.edgeFinset.card+7≤2*Fintype.card V)
 (v a b:V) (hab:a≠b) (hv:G.neighborFinset v={a,b}) (hab0:¬G.Adj a b)
 (hR:residual G a b⊆F.neighborFinset v)
 (hFar:∀ r∈residual G a b,∀ s∈residual G a b,r≠s→¬G.Adj r s∧¬∃ z,G.Adj r z∧G.Adj z s) : False := by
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
  have hva:G.Adj v a:=(G.mem_neighborFinset v a).mp (by rw [hv]; simp)
  have hvb:G.Adj v b:=(G.mem_neighborFinset v b).mp (by rw [hv]; simp)
  have hvr:v≠r:=fun h=>hrA (h ▸ hva)
  have hvs:v≠s:=fun h=>hsA (h ▸ hva)
  have hFarps:=hFar r hr s hs hrsne
  have hFps:F.Adj r s:=by
    by_contra h
    exact (hseed r s hrsne h).elim hFarps.1 hFarps.2
  have hFr:F.neighborFinset r={v,s}:=by
    have hsub:({v,s}:Finset V)⊆F.neighborFinset r:=by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact (F.mem_neighborFinset _ _).mpr ((F.mem_neighborFinset _ _).mp (hR hr)).symm
      · exact (F.mem_neighborFinset _ _).mpr hFps
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [card_pair hvs,F.card_neighborFinset_eq_degree,hf]
  have hFs:F.neighborFinset s={v,r}:=by
    have hsub:({v,r}:Finset V)⊆F.neighborFinset s:=by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact (F.mem_neighborFinset _ _).mpr ((F.mem_neighborFinset _ _).mp (hR hs)).symm
      · exact (F.mem_neighborFinset _ _).mpr hFps.symm
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [card_pair hvr,F.card_neighborFinset_eq_degree,hf]
  have hna:¬F.Adj r a:=by
    intro h
    have hm: a∈F.neighborFinset r:=(F.mem_neighborFinset _ _).mpr h
    rw [hFr,mem_insert,mem_singleton] at hm
    exact hm.elim hva.ne.symm hsa.symm
  have hnb:¬F.Adj r b:=by
    intro h
    have hm: b∈F.neighborFinset r:=(F.mem_neighborFinset _ _).mpr h
    rw [hFr,mem_insert,mem_singleton] at hm
    exact hm.elim hvb.ne.symm hsb.symm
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
  have hdist:3≤T.dist p q:=by
    have hpos:=hT.connected.pos_dist_of_ne (show p≠q from fun h=>hrsne (congrArg Subtype.val h))
    have hn1:T.dist p q≠1:=by
      intro h
      have hadj:T.Adj p q:=SimpleGraph.dist_eq_one_iff_adj.mp h
      exact hFarps.1 (SimpleGraph.deleteIncidenceSet_adj.mp (SimpleGraph.deleteIncidenceSet_adj.mp (show H.Adj r s from hadj)).1).1
    have hn2:T.dist p q≠2:=by
      intro h
      have hed:T.edist p q=2:=by rw [←(hT.connected p q).coe_dist_eq_edist,h]; rfl
      obtain ⟨z,hz⟩:=(SimpleGraph.edist_eq_two_iff.mp hed).2.2
      have h1:H.Adj r z.val:=hz.1
      have h2:H.Adj s z.val:=hz.2
      exact hFarps.2 ⟨z.val,(SimpleGraph.deleteIncidenceSet_adj.mp (SimpleGraph.deleteIncidenceSet_adj.mp h1).1).1,(SimpleGraph.deleteIncidenceSet_adj.mp (SimpleGraph.deleteIncidenceSet_adj.mp h2).1).1.symm⟩
    omega
  have hnear (Z:M.supp) (hzA:Z.val≠a) (hzB:Z.val≠b) (hzv:Z.val≠v) (hzr:Z.val≠r) (hzs:Z.val≠s):T.dist q Z≤2:=by
    have hnF:¬F.Adj s Z.val:=by
      intro h
      have hm:Z.val∈F.neighborFinset s:=(F.mem_neighborFinset _ _).2 h
      rw [hFs,mem_insert,mem_singleton] at hm
      exact hm.elim hzv hzr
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
  have hxN:=hnear X hxa hxb (fun h=>hxB (show G.Adj x b from (show x=v from h) ▸ hvb)) (fun h=>hrA (h ▸ hxA)) (fun h=>hsA (h ▸ hxA))
  have hyN:=hnear Y hya hyb (fun h=>hyA (show G.Adj y a from (show y=v from h) ▸ hva)) (fun h=>hrB (h ▸ hyB)) (fun h=>hsB (h ▸ hyB))
  rw [SimpleGraph.dist_comm (u:=p) (v:=q)] at hdist
  have hxD:=hT.dist_eq_dist_add_one_of_adj q hpx
  have hyD:=hT.dist_eq_dist_add_one_of_adj q hpy
  have hEq:=SeedTree.unique_closer_neighbor T hT q p X Y hpx.symm hpy.symm (by omega) (by omega)
  have hxy:x=y:=congrArg Subtype.val hEq
  exact hxB (hxy ▸ hyB)
#print axioms full_residual_wings
#print axioms twoFactor_far_roots_impossible
end SeedTwoHub
