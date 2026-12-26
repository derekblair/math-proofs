import TwoFactorMetric
open scoped BigOperators
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_mid_residual_order (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:8≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2)
    (he:G.edgeFinset.card+7≤2*Fintype.card V)
    (a b v:V) (hab:a≠b)
    (hv:G.neighborFinset v={a,b})
    (hA:5≤(wing G a b).card)
    (hR:residual G a b=F.neighborFinset v)
    (hMid:∀ x∈residual G a b,∀ y∈residual G a b,x≠y→∃ z,G.Adj x z∧G.Adj z y) :
    Fintype.card V≤14 := by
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
  obtain ⟨w,hw1,hw2⟩:=hMid r hr s hs hrsne
  have hwa:w≠a:=fun h=>hrA (h ▸ hw1)
  have hwb:w≠b:=fun h=>hrB (h ▸ hw1)
  have hwH:=HAdj hw1 hra hrb hwa hwb
  let c:M.supp:=⟨w,(M.mem_supp_congr_adj hwH).mp rfl⟩
  have hpc:T.Adj p c:=hwH
  have hqc:T.Adj q c:=(HAdj hw2 hwa hwb hsa hsb).symm
  have hdc:∀ x:M.supp,2≤T.dist x c→F.Adj r x.val∨F.Adj s x.val:=by
    intro x hx
    have hnot:¬(T.dist x p≤2∧T.dist x q≤2):=by
      intro h
      have hh:=SeedTree.radius_two_midpoint T hT p q c x hpq hpc hqc h.1 h.2
      omega
    have hor:2<T.dist p x∨2<T.dist q x:=by
      rw [SimpleGraph.dist_comm (u:=p) (v:=x),SimpleGraph.dist_comm (u:=q) (v:=x)]
      omega
    rcases hor with h|h
    · have hpx:p≠x:=fun he=>by rw [←he,SimpleGraph.dist_self] at h; omega
      exact Or.inl (hFarToF p x hr hpx h)
    · have hqx:q≠x:=fun he=>by rw [←he,SimpleGraph.dist_self] at h; omega
      exact Or.inr (hFarToF q x hs hqx h)
  let O:Finset M.supp:=univ.filter (fun x=>2≤T.dist x c)
  let N:Finset M.supp:=(T.neighborFinset c).erase p |>.erase q
  let L:=N.filter (fun x=>T.degree x=1)
  let I:=N\L
  have hpf:F.Adj r v:=((F.mem_neighborFinset v r).mp (hR ▸ hr)).symm
  have hqf:F.Adj s v:=((F.mem_neighborFinset v s).mp (hR ▸ hs)).symm
  have hO:O.card≤2:=by
    let Q:Finset V:=(F.neighborFinset r).erase v∪(F.neighborFinset s).erase v
    have hmap:Set.MapsTo (fun x:M.supp=>x.val) (O:Set M.supp) (Q:Set V):=by
      intro x hx
      rcases hdc x (mem_filter.mp hx).2 with h|h
      · exact mem_union_left _ (mem_erase.mpr ⟨hVnot x,(F.mem_neighborFinset r x.val).mpr h⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨hVnot x,(F.mem_neighborFinset s x.val).mpr h⟩)
    have hh:=card_le_card_of_injOn (fun x:M.supp=>x.val) hmap (fun _ _ _ _ h=>Subtype.ext h)
    have hU:=card_union_le ((F.neighborFinset r).erase v) ((F.neighborFinset s).erase v)
    rw [card_erase_of_mem ((F.mem_neighborFinset r v).mpr hpf),card_erase_of_mem ((F.mem_neighborFinset s v).mpr hqf),F.card_neighborFinset_eq_degree,F.card_neighborFinset_eq_degree,hf,hf] at hU
    exact hh.trans (by simpa [Q] using hU)
  have hOrd:∀ x∈N,x.val∈wing G a b∨x.val∈wing G b a:=by
    intro x hx
    have hxq:x≠q:=(mem_erase.mp hx).1
    have hxp:x≠p:=(mem_erase.mp (mem_erase.mp hx).2).1
    have hxR:x.val∉residual G a b:=by rw [hrs]; simp [show x.val≠r from fun h=>hxp (Subtype.ext h),show x.val≠s from fun h=>hxq (Subtype.ext h)]
    obtain ⟨hxa,hxb⟩:=hMhub x
    rcases outside_partition G a b x.val hxa hxb with h|h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hNoCommon x h).elim
    · exact (hxR h).elim
  have hL:L.card≤4:=by
    let AP:Finset V:=univ.filter (fun x=>G.neighborFinset x={a,c.val})
    let BP:Finset V:=univ.filter (fun x=>G.neighborFinset x={b,c.val})
    have hca: c.val≠a:=(hMhub c).1
    have hcb: c.val≠b:=(hMhub c).2
    have hmap:Set.MapsTo (fun x:M.supp=>x.val) (L:Set M.supp) ((↑(AP∪BP):Set V)):=by
      intro x hx
      change x.val∈AP∪BP
      have hxN:x∈N:=(mem_filter.mp hx).1
      have hxdeg:T.degree x=1:=(mem_filter.mp hx).2
      have hxc:T.Adj x c:=((T.mem_neighborFinset c x).mp (mem_erase.mp (mem_erase.mp hxN).2).2).symm
      have hxcH:H.Adj x.val c.val:=hxc
      have hxcG:G.Adj x.val c.val:=(SimpleGraph.deleteIncidenceSet_adj.mp (SimpleGraph.deleteIncidenceSet_adj.mp hxcH).1).1
      obtain ⟨hxa,hxb⟩:=hMhub x
      have huniq:∀ z:M.supp,T.Adj x z→z=c:=by
        obtain ⟨y,hy,hyu⟩:=SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hxdeg
        intro z hz
        exact (hyu z hz).trans (hyu c hxc).symm
      have hOther:∀ y:V,G.Adj x.val y→y≠a→y≠b→y=c.val:=by
        intro y hy hya hyb
        have hh:=HAdj hy hxa hxb hya hyb
        let z:M.supp:=⟨y,(M.mem_supp_congr_adj hh).mp x.property⟩
        exact congrArg Subtype.val (huniq z hh)
      rcases hOrd x hxN with ha|hb
      · obtain ⟨_,_,hax,hbx⟩:=wing_mem G a b x.val ha
        have heq:G.neighborFinset x.val={a,c.val}:=by
          ext y
          constructor
          · intro hy
            have hyG: G.Adj x.val y:=(G.mem_neighborFinset _ _).mp hy
            by_cases h:y=a
            · simp [h]
            · have hyb:y≠b:=fun h=>hbx (h ▸ hyG)
              have hh:=hOther y hyG h hyb
              simp [hh]
          · intro hy
            simp only [mem_insert,mem_singleton] at hy
            rcases hy with rfl|rfl
            · exact (G.mem_neighborFinset _ _).mpr hax
            · exact (G.mem_neighborFinset _ _).mpr hxcG
        exact mem_union_left _ (show x.val∈AP from mem_filter.mpr ⟨mem_univ _,heq⟩)
      · obtain ⟨_,_,hbx,hax⟩:=wing_mem G b a x.val hb
        have heq:G.neighborFinset x.val={b,c.val}:=by
          ext y
          constructor
          · intro hy
            have hyG:G.Adj x.val y:=(G.mem_neighborFinset _ _).mp hy
            by_cases h:y=b
            · simp [h]
            · have hya:y≠a:=fun h=>hax (h ▸ hyG)
              have hh:=hOther y hyG hya h
              simp [hh]
          · intro hy
            simp only [mem_insert,mem_singleton] at hy
            rcases hy with rfl|rfl
            · exact (G.mem_neighborFinset _ _).mpr hbx
            · exact (G.mem_neighborFinset _ _).mpr hxcG
        exact mem_union_right _ (show x.val∈BP from mem_filter.mpr ⟨mem_univ _,heq⟩)
    have hh:=card_le_card_of_injOn (fun x:M.supp=>x.val) hmap (fun _ _ _ _ h=>Subtype.ext h)
    have hU:=card_union_le AP BP
    have hAP:AP.card≤2:=twoFactor_pure_spokes_cap G F hn hseed hdis hf he a c.val hca.symm
    have hBP:BP.card≤2:=twoFactor_pure_spokes_cap G F hn hseed hdis hf he b c.val hcb.symm
    omega
  have hI:I.card≤1:=by
    let Q:Finset V:=(F.neighborFinset r).erase v
    have hQ:Q.card=1:=by
      dsimp [Q]
      rw [card_erase_of_mem ((F.mem_neighborFinset r v).mpr hpf),F.card_neighborFinset_eq_degree,hf]
    have hchild:∀ x∈I,∃ z:M.supp,T.Adj x z∧z≠c∧T.dist c z=2∧F.Adj r z.val:=by
      intro x hx
      have hxN:x∈N:=(mem_sdiff.mp hx).1
      have hxL:x∉L:=(mem_sdiff.mp hx).2
      have hxq:x≠q:=(mem_erase.mp hxN).1
      have hxp:x≠p:=(mem_erase.mp (mem_erase.mp hxN).2).1
      have hcx:T.Adj c x:=(T.mem_neighborFinset c x).mp (mem_erase.mp (mem_erase.mp hxN).2).2
      have hxne:T.degree x≠1:=fun h=>hxL (mem_filter.mpr ⟨hxN,h⟩)
      have hpos:0<(T.neighborFinset x).card:=card_pos.mpr ⟨c,(T.mem_neighborFinset x c).mpr hcx.symm⟩
      have hcard:2≤(T.neighborFinset x).card:=by rw [←T.card_neighborFinset_eq_degree] at hxne; omega
      have hnon:0<((T.neighborFinset x).erase c).card:=by
        rw [card_erase_of_mem ((T.mem_neighborFinset x c).mpr hcx.symm)]
        omega
      obtain ⟨z,hz⟩:=card_pos.mp hnon
      have hzc:z≠c:=(mem_erase.mp hz).1
      have hxz:T.Adj x z:=(T.mem_neighborFinset x z).mp (mem_erase.mp hz).2
      have hdx:T.dist c x=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hcx
      have hstep:=hT.dist_eq_dist_add_one_of_adj c hxz
      have hdz:T.dist c z=2:=by
        have hp:=hT.connected.pos_dist_of_ne hzc.symm
        omega
      have hdp:T.dist c p=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hpc.symm
      have hpstep:=hT.dist_eq_dist_add_one_of_adj p hcx
      have hpx:T.dist p x=2:=by
        rw [SimpleGraph.dist_comm (u:=p) (v:=c)] at hpstep
        have hp:=hT.connected.pos_dist_of_ne hxp.symm
        omega
      have hzstep:=hT.dist_eq_dist_add_one_of_adj p hxz
      have hpz:T.dist p z=3:=by
        by_contra! hrz
        have h1:T.dist p z=1:=by omega
        have hpzAdj:T.Adj p z:=SimpleGraph.dist_eq_one_iff_adj.mp h1
        have heq:=SeedTree.unique_closer_neighbor T hT c z p x hpzAdj hxz (by omega) (by omega)
        exact hxp heq.symm
      have hpzne:p≠z:=fun h=>by rw [←h,SimpleGraph.dist_self] at hpz; omega
      exact ⟨z,hxz,hzc,hdz,hFarToF p z hr hpzne (by omega)⟩
    let f: M.supp→V:=fun x=>if hx:x∈I then (hchild x hx).choose.val else r
    have hmap:Set.MapsTo f (I:Set M.supp) (Q:Set V):=by
      intro x hx
      have hh: x∈I:=hx
      have hz:=(hchild x hh).choose_spec
      dsimp [f]
      rw [dite_eq_left hh]
      exact mem_erase.mpr ⟨hVnot _,(F.mem_neighborFinset r _).mpr hz.2.2.2⟩
    have hinj:(I:Set M.supp).InjOn f:=by
      intro x hx y hy hxy
      have hxI:x∈I:=hx
      have hyI:y∈I:=hy
      have hzX:=(hchild x hxI).choose_spec
      have hzY:=(hchild y hyI).choose_spec
      dsimp [f] at hxy
      rw [dite_eq_left hxI,dite_eq_left hyI] at hxy
      have heq:(hchild x hxI).choose=(hchild y hyI).choose:=Subtype.ext hxy
      have hdx:T.dist c x=1:=SimpleGraph.dist_eq_one_iff_adj.mpr ((T.mem_neighborFinset c x).mp (mem_erase.mp (mem_erase.mp (mem_sdiff.mp hxI).1).2).2)
      have hdy:T.dist c y=1:=SimpleGraph.dist_eq_one_iff_adj.mpr ((T.mem_neighborFinset c y).mp (mem_erase.mp (mem_erase.mp (mem_sdiff.mp hyI).1).2).2)
      exact SeedTree.unique_closer_neighbor T hT c (hchild x hxI).choose x y hzX.1 (heq.symm ▸ hzY.1) (by rw [hdx,hzX.2.2.1]) (by rw [hdy,hzX.2.2.1])
    exact (card_le_card_of_injOn f hmap hinj).trans (by omega)
  have hcov:(univ:Finset M.supp)⊆insert c (insert p (insert q (L∪I∪O))):=by
    intro x _
    by_cases hxc:x=c
    · simp [hxc]
    by_cases hxp:x=p
    · simp [hxp]
    by_cases hxq:x=q
    · simp [hxq]
    by_cases hx:T.Adj c x
    · have hxN:x∈N:=mem_erase.mpr ⟨hxq,mem_erase.mpr ⟨hxp,(T.mem_neighborFinset c x).mpr hx⟩⟩
      by_cases hl:x∈L
      · simp [hl]
      · have hi:x∈I:=mem_sdiff.mpr ⟨hxN,hl⟩
        simp [hi]
    · have hO:x∈O:=mem_filter.mpr ⟨mem_univ _,by
        have hh:=hT.connected.one_lt_dist_of_ne_of_not_adj (Ne.symm hxc) hx
        rw [SimpleGraph.dist_comm (u:=c) (v:=x)] at hh
        omega⟩
      simp [hO]
  have hh:=card_le_card hcov
  rw [card_univ,←Nat.card_eq_fintype_card] at hh
  have hi1:=card_insert_le c (insert p (insert q (L∪I∪O)))
  have hi2:=card_insert_le p (insert q (L∪I∪O))
  have hi3:=card_insert_le q (L∪I∪O)
  have hu1:=card_union_le (L∪I) O
  have hu2:=card_union_le L I
  have hCsize:C.card≤2:=(twoFactor_large_wing_common_pure G F hn hseed hdis hf he a b hab hA (by omega)).2
  change Nat.card M.supp+C.card+2=Fintype.card V at hMcount
  omega
#print axioms twoFactor_mid_residual_order
end SeedTwoHub
