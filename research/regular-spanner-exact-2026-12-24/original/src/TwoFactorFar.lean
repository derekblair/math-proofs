import TwoFactorMetric
open scoped BigOperators
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_far_residual_order (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:8≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2)
    (he:G.edgeFinset.card+7≤2*Fintype.card V)
    (a b v:V) (hab:a≠b)
    (hv:G.neighborFinset v={a,b})
    (hA:5≤(wing G a b).card)
    (hR:residual G a b=F.neighborFinset v)
    (hFarRoots:∀ x∈residual G a b,∀ y∈residual G a b,x≠y→¬G.Adj x y∧¬∃ z,G.Adj x z∧G.Adj z y) :
    Fintype.card V≤11 := by
  classical
  let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
  let C:=common G a b
  have hR2:(residual G a b).card=2:=by rw [hR,F.card_neighborFinset_eq_degree,hf]
  obtain ⟨r,hr,hT0,hMcount,hHcount⟩:=twoFactor_large_wing_tree G F hn hseed hdis hf he a b hab hA (by omega)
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
  have HAdj:∀ {x y:V},G.Adj x y→x≠a→x≠b→y≠a→y≠b→H.Adj x y:=by
    intro x y h hxa hxb hya hyb
    exact SimpleGraph.deleteIncidenceSet_adj.mpr ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨h,hxa,hya⟩,hxb,hyb⟩
  have hrsH:=residual_connected G F 2 hseed (fun x=>le_of_eq (hf x)) (by omega) a b r s hab hr hs
  let p:M.supp:=⟨r,rfl⟩
  let q:M.supp:=⟨s,hrsH.symm⟩
  have hpq:p≠q:=fun h=>hrsne (congrArg Subtype.val h)
  have hMhub:∀ x:M.supp,x.val≠a∧x.val≠b:=by
    intro x
    have hh:H.Reachable x.val r:=SimpleGraph.ConnectedComponent.exact x.property
    constructor
    · intro heq
      have hEmpty:H.neighborSet a=∅:=by ext y; simp [H,SimpleGraph.neighborSet,SimpleGraph.deleteIncidenceSet_adj]
      exact (SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hra.symm hEmpty) (heq ▸ hh)
    · intro heq
      have hEmpty:H.neighborSet b=∅:=by ext y; simp [H,SimpleGraph.neighborSet,SimpleGraph.deleteIncidenceSet_adj]
      exact (SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hrb.symm hEmpty) (heq ▸ hh)
  have hNoCommon:∀ x:M.supp,x.val∉C:=by
    intro x hx
    have hpure:∀ y∈C,G.neighborFinset y={a,b}:=(twoFactor_large_wing_common_pure G F hn hseed hdis hf he a b hab hA (by omega)).1
    have hEmpty:H.neighborSet x.val=∅:=by
      ext y
      constructor
      · intro hy
        have he1:=SimpleGraph.deleteIncidenceSet_adj.mp hy
        have he2:=SimpleGraph.deleteIncidenceSet_adj.mp he1.1
        have hm: y∈G.neighborFinset x.val:=(G.mem_neighborFinset _ _).mpr he2.1
        rw [hpure _ hx] at hm
        simp only [mem_insert,mem_singleton] at hm
        exact False.elim (hm.elim he2.2.2 he1.2.2)
      · simp
    have hxr:x.val≠r:=by
      intro heq
      have hrC:r∈C:=heq ▸ hx
      exact hrA ((G.mem_neighborFinset a r).mp (mem_erase.mp (mem_inter.mp hrC).1).2).symm
    exact (SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hxr hEmpty) (SimpleGraph.ConnectedComponent.exact x.property)
  have hVnot:∀ x:M.supp,x.val≠v:=by
    intro x heq
    have hva:G.Adj v a:=(G.mem_neighborFinset v a).mp (by rw [hv]; simp)
    have hvb:G.Adj v b:=(G.mem_neighborFinset v b).mp (by rw [hv]; simp)
    have hvc:v∈C:=mem_inter.mpr ⟨mem_erase.mpr ⟨hvb.ne,(G.mem_neighborFinset a v).mpr hva.symm⟩,mem_erase.mpr ⟨hva.ne,(G.mem_neighborFinset b v).mpr hvb.symm⟩⟩
    exact hNoCommon x (heq.symm ▸ hvc)
  have hFarToF:∀ (z x:M.supp),z.val∈residual G a b→z≠x→2<T.dist z x→F.Adj z.val x.val:=by
    intro z x hz hzx hfar
    by_contra hnot
    have hne:z.val≠x.val:=fun h=>hzx (Subtype.ext h)
    obtain ⟨hza,hzb,hzA,hzB⟩:=residual_mem G a b z.val hz
    obtain ⟨hxa,hxb⟩:=hMhub x
    rcases hseed z.val x.val hne hnot with h|⟨w,h1,h2⟩
    · have hh:T.Adj z x:=HAdj h hza hzb hxa hxb
      have hd:=SimpleGraph.dist_eq_one_iff_adj.mpr hh
      omega
    · have hwa:w≠a:=fun h=>hzA (h ▸ h1)
      have hwb:w≠b:=fun h=>hzB (h ▸ h1)
      have hh1:=HAdj h1 hza hzb hwa hwb
      have hh2:=HAdj h2 hwa hwb hxa hxb
      let w':M.supp:=⟨w,(M.mem_supp_congr_adj hh1).mp z.property⟩
      have hh1':T.Adj z w':=hh1
      have hh2':T.Adj w' x:=hh2
      have hd:=T.dist_le (SimpleGraph.Walk.cons hh1' (SimpleGraph.Walk.cons hh2' SimpleGraph.Walk.nil))
      simp at hd
      omega
  have hd:3≤T.dist p q:=by
    have hpos:=hT.connected.pos_dist_of_ne hpq
    have hfar:=hFarRoots r hr s hs hrsne
    have hn1:T.dist p q≠1:=by
      intro hd
      have he:=SimpleGraph.dist_eq_one_iff_adj.mp hd
      have hh:=SimpleGraph.deleteIncidenceSet_adj.mp (show H.Adj r s from he)
      exact hfar.1 (SimpleGraph.deleteIncidenceSet_adj.mp hh.1).1
    have hn2:T.dist p q≠2:=by
      intro hd
      have hed: T.edist p q=2:=by
        rw [←(hT.connected p q).coe_dist_eq_edist,hd]
        rfl
      obtain ⟨z,hz⟩:=(SimpleGraph.edist_eq_two_iff.mp hed).2.2
      have hz1:H.Adj r z.val:=hz.1
      have hz2:H.Adj s z.val:=hz.2
      exact hfar.2 ⟨z.val,(SimpleGraph.deleteIncidenceSet_adj.mp (SimpleGraph.deleteIncidenceSet_adj.mp hz1).1).1,
        (SimpleGraph.deleteIncidenceSet_adj.mp (SimpleGraph.deleteIncidenceSet_adj.mp hz2).1).1.symm⟩
    omega
  let B:=((univ:Finset M.supp).filter (fun x=>T.dist p x≤2∧T.dist x q≤2))
  let O:=(univ:Finset M.supp)\B
  have hB:B.card≤5:=by
    by_cases hz:B.Nonempty
    · obtain ⟨z,hz⟩:=hz
      obtain ⟨hd1,hd2⟩:=(mem_filter.mp hz).2
      have htri:=hT.connected.dist_triangle (u:=p) (v:=z) (w:=q)
      have hD:T.dist p q≤4:=by omega
      obtain ⟨P,hP⟩:=hT.connected.exists_walk_length_eq_dist p q
      have hsub:B⊆P.support.toFinset:=by
        intro x hx
        obtain ⟨h1,h2⟩:=(mem_filter.mp hx).2
        exact List.mem_toFinset.mpr (SeedTree.radius_two_far_support T hT hd P hP x h1 h2)
      have hcard:=card_le_card hsub
      have hlen:=List.toFinset_card_le (l:=P.support)
      rw [P.length_support,hP] at hlen
      omega
    · have h:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hz)
      omega
  have hO:O.card≤2:=by
    have hpf:F.Adj r v:=((F.mem_neighborFinset v r).mp (hR ▸ hr)).symm
    have hqf:F.Adj s v:=((F.mem_neighborFinset v s).mp (hR ▸ hs)).symm
    let Q:Finset V:=(F.neighborFinset r).erase v∪(F.neighborFinset s).erase v
    have hmap:Set.MapsTo (fun x:M.supp=>x.val) (O:Set M.supp) (Q:Set V):=by
      intro x hx
      have hxB:x∉B:=(mem_sdiff.mp hx).2
      have hor:2<T.dist p x∨2<T.dist q x:=by
        have hn:¬(T.dist p x≤2∧T.dist x q≤2):=fun hh=>hxB (mem_filter.mpr ⟨mem_univ _,hh⟩)
        rw [SimpleGraph.dist_comm (u:=x) (v:=q)] at hn
        omega
      refine mem_union.mpr ?_
      rcases hor with h|h
      · have hpx:p≠x:=fun he=>by rw [←he,SimpleGraph.dist_self] at h; omega
        exact Or.inl (mem_erase.mpr ⟨hVnot x,(F.mem_neighborFinset r x.val).mpr (hFarToF p x hr hpx h)⟩)
      · have hqx:q≠x:=fun he=>by rw [←he,SimpleGraph.dist_self] at h; omega
        exact Or.inr (mem_erase.mpr ⟨hVnot x,(F.mem_neighborFinset s x.val).mpr (hFarToF q x hs hqx h)⟩)
    have hh:=card_le_card_of_injOn (fun x:M.supp=>x.val) hmap (fun _ _ _ _ h=>Subtype.ext h)
    have hU:=card_union_le ((F.neighborFinset r).erase v) ((F.neighborFinset s).erase v)
    rw [card_erase_of_mem ((F.mem_neighborFinset r v).mpr hpf),card_erase_of_mem ((F.mem_neighborFinset s v).mpr hqf),F.card_neighborFinset_eq_degree,F.card_neighborFinset_eq_degree,hf,hf] at hU
    exact hh.trans (by simpa [Q] using hU)
  have hBO:=card_sdiff_add_card_eq_card (subset_univ B)
  change O.card+B.card=(univ:Finset M.supp).card at hBO
  rw [card_univ,←Nat.card_eq_fintype_card] at hBO
  have hCsize:C.card≤2:=(twoFactor_large_wing_common_pure G F hn hseed hdis hf he a b hab hA (by omega)).2
  change Nat.card M.supp+C.card+2=Fintype.card V at hMcount
  omega
#print axioms twoFactor_far_residual_order
end SeedTwoHub
