import AdjacentMetricFar
import AdjacentTreeLeafBound
open scoped BigOperators
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_common_one_adjacent_final (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:8≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2)
    (he:G.edgeFinset.card+7≤2*Fintype.card V)
    (a b v:V) (hab:a≠b) (hab0:¬G.Adj a b)
    (hv:G.neighborFinset v={a,b})
    (hC1:(common G a b).card=1)
    (hR:residual G a b⊆F.neighborFinset v)
    (hAdj:∀ x∈residual G a b,∀ y∈residual G a b,x≠y→G.Adj x y) :
    Fintype.card V≤10 := by
  classical
  let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
  let C:=common G a b
  obtain ⟨hR2,_,_,hPure,r,hr,hT0,hM⟩:=twoFactor_anchor_tree_general G F hn hseed hdis hf he v a b hab hv hab0 hR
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
  have hrsH:H.Adj r s:=HAdj (hAdj r hr s hs hrsne) hra hrb hsa hsb
  let p:M.supp:=⟨r,rfl⟩
  let q:M.supp:=⟨s,(M.mem_supp_congr_adj hrsH).mp rfl⟩
  have hpq:T.Adj p q:=hrsH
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
    have hpure:∀ y∈C,G.neighborFinset y={a,b}:=hPure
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
  let W:=((univ:Finset M.supp).erase p).erase q
  let N:=W.filter (fun x=>T.Adj p x∨T.Adj q x)
  let L:=N.filter (fun x=>T.degree x=1)
  let O:=W\N
  have hO:O.card≤2:=by
    have hpf:F.Adj r v:=((F.mem_neighborFinset v r).mp (hR hr)).symm
    have hqf:F.Adj s v:=((F.mem_neighborFinset v s).mp (hR hs)).symm
    let Q:Finset V:=(F.neighborFinset r).erase v∪(F.neighborFinset s).erase v
    have hmap:Set.MapsTo (fun x:M.supp=>x.val) (O:Set M.supp) (Q:Set V):=by
      intro x hx
      have hxW:x∈W:=(mem_sdiff.mp hx).1
      have hxn:x∉N:=(mem_sdiff.mp hx).2
      have hxq:x≠q:=(mem_erase.mp hxW).1
      have hxp:x≠p:=(mem_erase.mp (mem_erase.mp hxW).2).1
      have hno:¬T.Adj p x∧¬T.Adj q x:=by
        constructor
        · intro h; exact hxn (mem_filter.mpr ⟨hxW,Or.inl h⟩)
        · intro h; exact hxn (mem_filter.mpr ⟨hxW,Or.inr h⟩)
      have hdiff:=hT.dist_eq_dist_add_one_of_adj x hpq
      have hdp:2≤T.dist x p:=by
        have hp0:=SimpleGraph.Reachable.pos_dist_of_ne (hT.connected x p) hxp
        have hp1:T.dist x p≠1:=fun h=>hno.1 (SimpleGraph.dist_eq_one_iff_adj.mp h).symm
        omega
      have hdq:2≤T.dist x q:=by
        have hq0:=SimpleGraph.Reachable.pos_dist_of_ne (hT.connected x q) hxq
        have hq1:T.dist x q≠1:=fun h=>hno.2 (SimpleGraph.dist_eq_one_iff_adj.mp h).symm
        omega
      have hor:2<T.dist p x∨2<T.dist q x:=by rw [SimpleGraph.dist_comm (u:=p) (v:=x),SimpleGraph.dist_comm (u:=q) (v:=x)]; omega
      refine mem_union.mpr ?_
      rcases hor with h|h
      · exact Or.inl (mem_erase.mpr ⟨hVnot x,(F.mem_neighborFinset r x.val).mpr (hFarToF p x hr hxp.symm h)⟩)
      · exact Or.inr (mem_erase.mpr ⟨hVnot x,(F.mem_neighborFinset s x.val).mpr (hFarToF q x hs hxq.symm h)⟩)
    have hh:=card_le_card_of_injOn (fun x:M.supp=>x.val) hmap (fun _ _ _ _ h=>Subtype.ext h)
    have hU:=card_union_le ((F.neighborFinset r).erase v) ((F.neighborFinset s).erase v)
    rw [card_erase_of_mem ((F.mem_neighborFinset r v).mpr hpf),card_erase_of_mem ((F.mem_neighborFinset s v).mpr hqf),F.card_neighborFinset_eq_degree,F.card_neighborFinset_eq_degree,hf,hf] at hU
    exact hh.trans (by simpa [Q] using hU)
  have hL:L.card≤4:=by
    let Q:=F.neighborFinset a∪F.neighborFinset b
    have hmap:Set.MapsTo (fun x:M.supp=>x.val) (L:Set M.supp) (Q:Set V):=by
      intro x hx
      have hxN:x∈N:=(mem_filter.mp hx).1
      have hxdeg:T.degree x=1:=(mem_filter.mp hx).2
      obtain ⟨hxW,hxAdj⟩:=mem_filter.mp hxN
      obtain ⟨hxa,hxb⟩:=hMhub x
      have hxq:x≠q:=(mem_erase.mp hxW).1
      have hxp:x≠p:=(mem_erase.mp (mem_erase.mp hxW).2).1
      have hxR:x.val∉residual G a b:=by rw [hrs]; simp [show x.val≠r from fun h=>hxp (Subtype.ext h),show x.val≠s from fun h=>hxq (Subtype.ext h)]
      obtain ⟨z,hzR,hzAdj⟩:∃ z:M.supp,z.val∈residual G a b∧T.Adj x z:=by
        rcases hxAdj with hp|hq
        · exact ⟨p,hr,hp.symm⟩
        · exact ⟨q,hs,hq.symm⟩
      obtain ⟨hza,hzb,hzA,hzB⟩:=residual_mem G a b z.val hzR
      have huniq:∀ w:M.supp,T.Adj x w→w=z:=by
        obtain ⟨y,hy,hyu⟩:=SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hxdeg
        intro w hw
        exact (hyu w hw).trans (hyu z hzAdj).symm
      have hwing:x.val∈wing G a b∨x.val∈wing G b a:=by
        rcases outside_partition G a b x.val hxa hxb with h|h|h|h
        · exact Or.inl h
        · exact Or.inr h
        · exact (hNoCommon x h).elim
        · exact (hxR h).elim
      rcases hwing with ha|hb
      · have hxB:¬G.Adj x.val b:=(wing_mem G a b x.val ha).2.2.2
        have hF:F.Adj x.val b:=by
          by_contra hnot
          rcases hseed x.val b hxb hnot with hh|⟨w,h1,h2⟩
          · exact hxB hh
          · have hwa:w≠a:=fun h=>hab0 (h ▸ h2)
            have hwb:w≠b:=fun h=>hxB (h ▸ h1)
            have hh:=HAdj h1 hxa hxb hwa hwb
            let w':M.supp:=⟨w,(M.mem_supp_congr_adj hh).mp x.property⟩
            have hw':w'=z:=huniq w' hh
            exact hzB (congrArg Subtype.val hw' ▸ h2)
        exact mem_union_right _ ((F.mem_neighborFinset b x.val).mpr hF.symm)
      · have hxA:¬G.Adj x.val a:=(wing_mem G b a x.val hb).2.2.2
        have hF:F.Adj x.val a:=by
          by_contra hnot
          rcases hseed x.val a hxa hnot with hh|⟨w,h1,h2⟩
          · exact hxA hh
          · have hwa:w≠a:=fun h=>hxA (h ▸ h1)
            have hwb:w≠b:=fun h=>hab0 (h ▸ h2).symm
            have hh:=HAdj h1 hxa hxb hwa hwb
            let w':M.supp:=⟨w,(M.mem_supp_congr_adj hh).mp x.property⟩
            have hw':w'=z:=huniq w' hh
            exact hzA (congrArg Subtype.val hw' ▸ h2)
        exact mem_union_left _ ((F.mem_neighborFinset a x.val).mpr hF.symm)
    have hh:=card_le_card_of_injOn (fun x:M.supp=>x.val) hmap (fun _ _ _ _ h=>Subtype.ext h)
    have hU:=card_union_le (F.neighborFinset a) (F.neighborFinset b)
    rw [F.card_neighborFinset_eq_degree,F.card_neighborFinset_eq_degree,hf,hf] at hU
    exact hh.trans (by simpa [Q] using hU)

  have hwing (x:M.supp) (hxp:x≠p) (hxq:x≠q):x.val∈wing G a b∨x.val∈wing G b a:=by
    obtain ⟨hxa,hxb⟩:=hMhub x
    rcases outside_partition G a b x.val hxa hxb with h|h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hNoCommon x h).elim
    · rw [hrs,mem_insert,mem_singleton] at h
      exact (h.elim (fun h=>hxp (Subtype.ext h)) (fun h=>hxq (Subtype.ext h))).elim
  have leafRoot (x:M.supp) (hx:x∈L):∃ z:M.supp,(z=p∨z=q)∧T.Adj x z ∧ ∀ y,T.Adj x y→y=z:=by
    obtain ⟨hn,hdeg⟩:=mem_filter.mp hx
    obtain ⟨_,hadj⟩:=mem_filter.mp hn
    obtain ⟨z,hz,hzu⟩:=SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
    rcases hadj with h|h
    · exact ⟨p,Or.inl rfl,h.symm,fun y hy=>(hzu y hy).trans (hzu p h.symm).symm⟩
    · exact ⟨q,Or.inr rfl,h.symm,fun y hy=>(hzu y hy).trans (hzu q h.symm).symm⟩
  have leafA (x:M.supp) (hx:x∈L) (hxA:x.val∈wing G a b):F.Adj x.val b:=by
    obtain ⟨z,hz,hxz,huniq⟩:=leafRoot x hx
    apply wing_far_hub G F hseed a b x.val hab0 hxA hPure
    intro y hy hxy
    obtain ⟨hyb,hya,hyB,hyA⟩:=wing_mem G b a y hy
    obtain ⟨hxa,hxb⟩:=hMhub x
    have hH:=HAdj hxy hxa hxb hya hyb
    let Y:M.supp:=⟨y,(M.mem_supp_congr_adj hH).mp x.property⟩
    have hY:=huniq Y hH
    rcases hz with h|h
    · have he:y=r:=congrArg Subtype.val (hY.trans h)
      exact hrB (he ▸ hyB)
    · have he:y=s:=congrArg Subtype.val (hY.trans h)
      exact hsB (he ▸ hyB)
  have leafB (x:M.supp) (hx:x∈L) (hxB:x.val∈wing G b a):F.Adj x.val a:=by
    obtain ⟨z,hz,hxz,huniq⟩:=leafRoot x hx
    apply wing_far_hub G F hseed b a x.val (fun h=>hab0 h.symm) hxB (fun z hz=>(hPure z (by simpa [common,inter_comm] using hz)).trans (pair_comm _ _))
    intro y hy hxy
    obtain ⟨hya,hyb,hyA,hyB⟩:=wing_mem G a b y hy
    obtain ⟨hxa,hxb⟩:=hMhub x
    have hH:=HAdj hxy hxa hxb hya hyb
    let Y:M.supp:=⟨y,(M.mem_supp_congr_adj hH).mp x.property⟩
    have hY:=huniq Y hH
    rcases hz with h|h
    · have he:y=r:=congrArg Subtype.val (hY.trans h)
      exact hrA (he ▸ hyA)
    · have he:y=s:=congrArg Subtype.val (hY.trans h)
      exact hsA (he ▸ hyA)
  let LA:=L.filter (fun x=>x.val∈wing G a b)
  let LB:=L.filter (fun x=>x.val∈wing G b a)
  have hLA:LA.card≤2:=by
    have hm:Set.MapsTo (fun x:M.supp=>x.val) (LA:Set M.supp) (F.neighborFinset b:Set V):=by
      intro x hx
      exact (F.mem_neighborFinset _ _).mpr (leafA x (mem_filter.mp hx).1 (mem_filter.mp hx).2).symm
    have hh:=card_le_card_of_injOn (fun x:M.supp=>x.val) hm (fun _ _ _ _ h=>Subtype.ext h)
    rw [F.card_neighborFinset_eq_degree,hf] at hh
    exact hh
  have hLB:LB.card≤2:=by
    have hm:Set.MapsTo (fun x:M.supp=>x.val) (LB:Set M.supp) (F.neighborFinset a:Set V):=by
      intro x hx
      exact (F.mem_neighborFinset _ _).mpr (leafB x (mem_filter.mp hx).1 (mem_filter.mp hx).2).symm
    have hh:=card_le_card_of_injOn (fun x:M.supp=>x.val) hm (fun _ _ _ _ h=>Subtype.ext h)
    rw [F.card_neighborFinset_eq_degree,hf] at hh
    exact hh
  have hLsum:L.card=LA.card+LB.card:=by
    have hEq:LA∪LB=L:=by
      ext x
      constructor
      · intro h
        exact (mem_union.mp h).elim (fun h=>(mem_filter.mp h).1) (fun h=>(mem_filter.mp h).1)
      · intro h
        have hxW:x∈W:=(mem_filter.mp (mem_filter.mp h).1).1
        rcases hwing x (mem_erase.mp (mem_erase.mp hxW).2).1 (mem_erase.mp hxW).1 with ha|hb
        · exact mem_union_left _ (mem_filter.mpr ⟨h,ha⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨h,hb⟩)
    have hdisj:Disjoint LA LB:=by
      rw [disjoint_left]
      intro x hx ha
      have hxa: x.val∈wing G a b:=(mem_filter.mp hx).2
      have hxb: x.val∈wing G b a:=(mem_filter.mp ha).2
      exact (mem_sdiff.mp hxa).2 (mem_sdiff.mp hxb).1
    rw [←hEq,card_union_of_disjoint hdisj]
  have outerRoot (x:M.supp) (hx:x∈O):F.Adj r x.val∨F.Adj s x.val:=by
    have hxW:x∈W:=(mem_sdiff.mp hx).1
    have hxq:x≠q:=(mem_erase.mp hxW).1
    have hxp:x≠p:=(mem_erase.mp (mem_erase.mp hxW).2).1
    have hno:¬T.Adj p x∧¬T.Adj q x:=by
      constructor <;> intro h
      · exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxW,Or.inl h⟩)
      · exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxW,Or.inr h⟩)
    have hdp:2≤T.dist p x:=by
      have hpos:=hT.connected.pos_dist_of_ne hxp.symm
      have hn1:T.dist p x≠1:=fun h=>hno.1 (SimpleGraph.dist_eq_one_iff_adj.mp h)
      omega
    have hdq:2≤T.dist q x:=by
      have hpos:=hT.connected.pos_dist_of_ne hxq.symm
      have hn1:T.dist q x≠1:=fun h=>hno.2 (SimpleGraph.dist_eq_one_iff_adj.mp h)
      omega
    have hdiff:=hT.dist_eq_dist_add_one_of_adj x hpq
    rw [SimpleGraph.dist_comm (u:=x) (v:=p),SimpleGraph.dist_comm (u:=x) (v:=q)] at hdiff
    have hor:2<T.dist p x∨2<T.dist q x:=by omega
    exact hor.elim (fun h=>Or.inl (hFarToF p x hr hxp.symm h)) (fun h=>Or.inr (hFarToF q x hs hxq.symm h))
  have outerLeafFar (x y:M.supp) (hx:x∈O) (hy:y∈L):2<T.dist x y:=by
    obtain ⟨z,hz,hyz,huniq⟩:=leafRoot y hy
    have hxW:x∈W:=(mem_sdiff.mp hx).1
    have hnot:x∉N:=(mem_sdiff.mp hx).2
    have hxy:x≠y:=fun h=>hnot (h ▸ (mem_filter.mp hy).1)
    have hzNe:x≠z:=by
      rcases hz with h|h
      · exact fun hh=>(mem_erase.mp (mem_erase.mp hxW).2).1 (hh.trans h)
      · exact fun hh=>(mem_erase.mp hxW).1 (hh.trans h)
    have hno:¬T.Adj z x:=by
      intro h
      rcases hz with hh|hh
      · exact hnot (mem_filter.mpr ⟨hxW,Or.inl (hh ▸ h)⟩)
      · exact hnot (mem_filter.mpr ⟨hxW,Or.inr (hh ▸ h)⟩)
    have hd:2≤T.dist x z:=by
      have hp:=hT.connected.pos_dist_of_ne hzNe
      have h1:T.dist x z≠1:=fun h=>hno (SimpleGraph.dist_eq_one_iff_adj.mp h).symm
      omega
    have hdiff:=hT.dist_eq_dist_add_one_of_adj x hyz
    have hpos:=hT.connected.pos_dist_of_ne hxy
    by_contra! h
    have hdy:T.dist x y+1=T.dist x z∨T.dist x z+1=T.dist x y:=by omega
    rcases hdy with hdy|hdy
    · obtain ⟨P,hP⟩:=hT.connected.exists_walk_length_eq_dist x y
      have hdlen:(P.concat hyz).length=T.dist x z:=by rw [SimpleGraph.Walk.length_concat,hP,hdy]
      have hlast:T.dist x y+1=T.dist x z:=hdy
      have h2:T.dist x y≤2:=h
      have h1:T.dist x y≠1:=by
        intro h1
        exact hzNe (huniq x (SimpleGraph.dist_eq_one_iff_adj.mp h1).symm)
      have hdy2:T.dist x y=2:=by omega
      have hed:T.edist x y=2:=by rw [←(hT.connected x y).coe_dist_eq_edist,hdy2]; rfl
      obtain ⟨u,hu⟩:=(SimpleGraph.edist_eq_two_iff.mp hed).2.2
      have huz:u=z:=huniq u hu.2
      exact hno (huz ▸ hu.1.symm)
    · omega
  have outerA (x:M.supp) (hx:x∈O) (ha:x.val∈wing G a b):LB.card≤1:=by
    obtain ⟨t,ht,htF⟩:∃ t∈residual G a b,F.Adj t x.val:=by
      rcases outerRoot x hx with h|h
      · exact ⟨r,hr,h⟩
      · exact ⟨s,hs,h⟩
    have hSlot:t∈F.neighborFinset x.val:=(F.mem_neighborFinset _ _).mpr htF.symm
    have hm:Set.MapsTo (fun y:M.supp=>y.val) (LB:Set M.supp) ((F.neighborFinset x.val).erase t:Set V):=by
      intro y hy
      have hyl:y∈L:=(mem_filter.mp hy).1
      have hyB:y.val∈wing G b a:=(mem_filter.mp hy).2
      have hne:y.val≠t:=fun h=>(residual_mem G a b t ht).2.2.2 (h ▸ (wing_mem G b a y.val hyB).2.2.1)
      exact mem_erase.mpr ⟨hne,(F.mem_neighborFinset _ _).mpr (cross_wing_far_in_tree G F hseed a b r x y ha hyB (outerLeafFar x y hx hyl))⟩
    have hh:=card_le_card_of_injOn (fun y:M.supp=>y.val) hm (fun _ _ _ _ h=>Subtype.ext h)
    rw [card_erase_of_mem hSlot,F.card_neighborFinset_eq_degree,hf] at hh
    omega
  have outerB (x:M.supp) (hx:x∈O) (hb:x.val∈wing G b a):LA.card≤1:=by
    obtain ⟨t,ht,htF⟩:∃ t∈residual G a b,F.Adj t x.val:=by
      rcases outerRoot x hx with h|h
      · exact ⟨r,hr,h⟩
      · exact ⟨s,hs,h⟩
    have hSlot:t∈F.neighborFinset x.val:=(F.mem_neighborFinset _ _).mpr htF.symm
    have hm:Set.MapsTo (fun y:M.supp=>y.val) (LA:Set M.supp) ((F.neighborFinset x.val).erase t:Set V):=by
      intro y hy
      have hyl:y∈L:=(mem_filter.mp hy).1
      have hyA:y.val∈wing G a b:=(mem_filter.mp hy).2
      have hne:y.val≠t:=fun h=>(residual_mem G a b t ht).2.2.1 (h ▸ (wing_mem G a b y.val hyA).2.2.1)
      have hd:2<T.dist y x:=by rw [SimpleGraph.dist_comm]; exact outerLeafFar x y hx hyl
      exact mem_erase.mpr ⟨hne,(F.mem_neighborFinset _ _).mpr (cross_wing_far_in_tree G F hseed a b r y x hyA hb hd).symm⟩
    have hh:=card_le_card_of_injOn (fun y:M.supp=>y.val) hm (fun _ _ _ _ h=>Subtype.ext h)
    rw [card_erase_of_mem hSlot,F.card_neighborFinset_eq_degree,hf] at hh
    omega
  have ow (x:M.supp) (hx:x∈O):x.val∈wing G a b∨x.val∈wing G b a:=by
    have hxW:x∈W:=(mem_sdiff.mp hx).1
    exact hwing x (mem_erase.mp (mem_erase.mp hxW).2).1 (mem_erase.mp hxW).1
  have hL3:0<O.card→L.card≤3:=by
    intro ho
    obtain ⟨x,hx⟩:=card_pos.mp ho
    rcases ow x hx with ha|hb
    · have :=outerA x hx ha; omega
    · have :=outerB x hx hb; omega
  have bothA (x z:M.supp) (hx:x∈O) (hz:z∈O) (hneq:x≠z)
      (ha:x.val∈wing G a b) (hza:z.val∈wing G a b):LB.card=0:=by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hyl:y∈L:=(mem_filter.mp hy).1
    have hyB:y.val∈wing G b a:=(mem_filter.mp hy).2
    have h1:F.Adj y.val x.val:=(cross_wing_far_in_tree G F hseed a b r x y ha hyB (outerLeafFar x y hx hyl)).symm
    have h2:F.Adj y.val z.val:=(cross_wing_far_in_tree G F hseed a b r z y hza hyB (outerLeafFar z y hz hyl)).symm
    have h3:=leafB y hyl hyB
    have hsub:({a,x.val,z.val}:Finset V)⊆F.neighborFinset y.val:=by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact (F.mem_neighborFinset _ _).mpr h3
      · exact (F.mem_neighborFinset _ _).mpr h1
      · exact (F.mem_neighborFinset _ _).mpr h2
    have hh:=card_le_card hsub
    have h1':a≠x.val:=(hMhub x).1.symm
    have h2':a≠z.val:=(hMhub z).1.symm
    rw [card_insert_of_notMem (by simp [h1',h2']),card_pair (show x.val≠z.val from fun h=>hneq (Subtype.ext h)),F.card_neighborFinset_eq_degree,hf] at hh
    omega
  have bothB (x z:M.supp) (hx:x∈O) (hz:z∈O) (hneq:x≠z)
      (hb:x.val∈wing G b a) (hzb:z.val∈wing G b a):LA.card=0:=by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hyl:y∈L:=(mem_filter.mp hy).1
    have hyA:y.val∈wing G a b:=(mem_filter.mp hy).2
    have h1:F.Adj y.val x.val:=cross_wing_far_in_tree G F hseed a b r y x hyA hb (by rw [SimpleGraph.dist_comm]; exact outerLeafFar x y hx hyl)
    have h2:F.Adj y.val z.val:=cross_wing_far_in_tree G F hseed a b r y z hyA hzb (by rw [SimpleGraph.dist_comm]; exact outerLeafFar z y hz hyl)
    have h3:=leafA y hyl hyA
    have hsub:({b,x.val,z.val}:Finset V)⊆F.neighborFinset y.val:=by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact (F.mem_neighborFinset _ _).mpr h3
      · exact (F.mem_neighborFinset _ _).mpr h1
      · exact (F.mem_neighborFinset _ _).mpr h2
    have hh:=card_le_card hsub
    have h1':b≠x.val:=(hMhub x).2.symm
    have h2':b≠z.val:=(hMhub z).2.symm
    rw [card_insert_of_notMem (by simp [h1',h2']),card_pair (show x.val≠z.val from fun h=>hneq (Subtype.ext h)),F.card_neighborFinset_eq_degree,hf] at hh
    omega
  have hL2:O.card=2→L.card≤2:=by
    intro h
    obtain ⟨x,z,hxz,hOeq⟩:=card_eq_two.mp h
    have hx:x∈O:=by rw [hOeq]; simp
    have hz:z∈O:=by rw [hOeq]; simp
    rcases ow x hx with ha|hb <;> rcases ow z hz with hza|hzb
    · have :=bothA x z hx hz hxz ha hza; omega
    · have :=outerA x hx ha; have :=outerB z hz hzb; omega
    · have :=outerB x hx hb; have :=outerA z hz hza; omega
    · have :=bothB x z hx hz hxz hb hzb; omega
  have hsize:=SeedTree.adjacent_root_leaf_bound T hT p q hpq
  change Fintype.card M.supp≤L.card+2*O.card+2 at hsize
  have hsub:C⊆outside a b:=fun x hx=>hubNeighbors_subset G a b (mem_inter.mp hx).1
  have hpart:=card_sdiff_add_card_eq_card hsub
  change (outside a b\C).card+C.card=(outside a b).card at hpart
  have hCard:M.supp.toFinset.card=Nat.card M.supp:=by rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card']
  change M.supp.toFinset=outside a b\C at hM
  rw [←hM,hCard,Nat.card_eq_fintype_card] at hpart
  have hOut:=outside_card a b hab
  change C.card=1 at hC1
  by_contra! hn11
  have hOexact:O.card=2:=by
    by_contra h
    by_cases hpos:0<O.card
    · have :=hL3 hpos; omega
    · omega
  have hLtwo:L.card=2:=by have :=hL2 hOexact; omega
  obtain ⟨X0,Y0,hXY0,hOeq0⟩:=card_eq_two.mp hOexact
  have hX0:X0∈O:=by rw [hOeq0]; simp
  have hY0:Y0∈O:=by rw [hOeq0]; simp
  have hFpv:F.Adj r v:=((F.mem_neighborFinset v r).mp (hR hr)).symm
  have hFqv:F.Adj s v:=((F.mem_neighborFinset v s).mp (hR hs)).symm
  have full (u w t:V) (hne:u≠w) (h1:F.Adj t u) (h2:F.Adj t w):F.neighborFinset t={u,w}:=by
    have hsub:({u,w}:Finset V)⊆F.neighborFinset t:=by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact (F.mem_neighborFinset _ _).mpr h1
      · exact (F.mem_neighborFinset _ _).mpr h2
    apply (eq_of_subset_of_card_le hsub ?_).symm
    rw [card_pair hne,F.card_neighborFinset_eq_degree,hf]
  have noSameRoot (t:V) (hTv:F.Adj t v) (x y:M.supp) (hxy:x≠y)
      (hTx:F.Adj t x.val) (hTy:F.Adj t y.val):False:=by
    have hfull:=full v x.val t (hVnot x).symm hTv hTx
    have hm:y.val∈F.neighborFinset t:=(F.mem_neighborFinset _ _).mpr hTy
    rw [hfull,mem_insert,mem_singleton] at hm
    exact hm.elim (hVnot y) (fun h=>hxy (Subtype.ext h).symm)
  have orient:∃ X Y:M.supp,X≠Y∧O={X,Y}∧F.Adj s X.val∧F.Adj r Y.val:=by
    rcases outerRoot X0 hX0 with hx|hx <;> rcases outerRoot Y0 hY0 with hy|hy
    · exact (noSameRoot r hFpv X0 Y0 hXY0 hx hy).elim
    · exact ⟨Y0,X0,hXY0.symm,hOeq0.trans (pair_comm _ _),hy,hx⟩
    · exact ⟨X0,Y0,hXY0,hOeq0,hx,hy⟩
    · exact (noSameRoot s hFqv X0 Y0 hXY0 hx hy).elim
  obtain ⟨X,Y,hXY,hOeq,hFsX,hFrY⟩:=orient
  have hXO:X∈O:=by rw [hOeq]; simp
  have hYO:Y∈O:=by rw [hOeq]; simp
  have hFs:=full v X.val s (hVnot X).symm hFqv hFsX
  have hFr:=full v Y.val r (hVnot Y).symm hFpv hFrY
  have hrootDist (x:M.supp) (hx:x∈O):2≤T.dist p x∧2≤T.dist q x:=by
    have hxW:x∈W:=(mem_sdiff.mp hx).1
    have hxp:x≠p:=(mem_erase.mp (mem_erase.mp hxW).2).1
    have hxq:x≠q:=(mem_erase.mp hxW).1
    have hnot:x∉N:=(mem_sdiff.mp hx).2
    have hd1:=hT.connected.pos_dist_of_ne hxp.symm
    have hd2:=hT.connected.pos_dist_of_ne hxq.symm
    have h1:T.dist p x≠1:=fun h=>hnot (mem_filter.mpr ⟨hxW,Or.inl (SimpleGraph.dist_eq_one_iff_adj.mp h)⟩)
    have h2:T.dist q x≠1:=fun h=>hnot (mem_filter.mpr ⟨hxW,Or.inr (SimpleGraph.dist_eq_one_iff_adj.mp h)⟩)
    omega
  have hXp:T.dist p X=2:=by
    have hd:=hrootDist X hXO
    by_contra h
    have hn:p≠X:=by
      intro h
      have hd0:T.dist p X=0:=by rw [←h,SimpleGraph.dist_self]
      omega
    have hF:=hFarToF p X hr hn (by omega)
    exact noSameRoot r hFpv X Y hXY hF hFrY
  have hYq:T.dist q Y=2:=by
    have hd:=hrootDist Y hYO
    by_contra h
    have hF:=hFarToF q Y hs (fun h=>by rw [←h,SimpleGraph.dist_self] at hd; omega) (by omega)
    exact noSameRoot s hFqv X Y hXY hFsX hF
  have hXq:T.dist q X=3:=by
    have hd:=hrootDist X hXO
    have hh:=hT.dist_eq_dist_add_one_of_adj X hpq
    rw [SimpleGraph.dist_comm (u:=X) (v:=p),SimpleGraph.dist_comm (u:=X) (v:=q)] at hh
    omega
  have hYp:T.dist p Y=3:=by
    have hd:=hrootDist Y hYO
    have hh:=hT.dist_eq_dist_add_one_of_adj Y hpq
    rw [SimpleGraph.dist_comm (u:=Y) (v:=p),SimpleGraph.dist_comm (u:=Y) (v:=q)] at hh
    omega
  have hedX:T.edist p X=2:=by rw [←(hT.connected p X).coe_dist_eq_edist,hXp]; rfl
  have hedY:T.edist q Y=2:=by rw [←(hT.connected q Y).coe_dist_eq_edist,hYq]; rfl
  obtain ⟨U,hU⟩:=(SimpleGraph.edist_eq_two_iff.mp hedX).2.2
  obtain ⟨V',hV⟩:=(SimpleGraph.edist_eq_two_iff.mp hedY).2.2
  have hpU:T.Adj p U:=hU.1
  have hUX:T.Adj U X:=hU.2.symm
  have hqV:T.Adj q V':=hV.1
  have hVY:T.Adj V' Y:=hV.2.symm
  have hUq:U≠q:=fun h=>by have hh:T.Adj q X:=h ▸ hUX; have :=SimpleGraph.dist_eq_one_iff_adj.mpr hh; omega
  have hVp:V'≠p:=fun h=>by have hh:T.Adj p Y:=h ▸ hVY; have :=SimpleGraph.dist_eq_one_iff_adj.mpr hh; omega
  obtain ⟨hXYfar,hUYfar,hVXfar⟩:=SeedTree.adjacent_root_outer_far T hT p q U V' X Y hpq hpU hqV hUX hVY hUq hVp hXp hXq hYp
  -- final color cases follow in next bounded block.

  have hUN:U∈N:=by
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hUq,mem_erase.mpr ⟨hpU.ne.symm,mem_univ _⟩⟩,Or.inl hpU⟩
  have hVN:V'∈N:=by
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hqV.ne.symm,mem_erase.mpr ⟨hVp,mem_univ _⟩⟩,Or.inr hqV⟩
  have hUL:U∉L:=by
    intro h
    obtain ⟨z,hz,hUz,huniq⟩:=leafRoot U h
    have he:p=X:=(huniq p hpU.symm).trans (huniq X hUX).symm
    rw [←he,SimpleGraph.dist_self] at hXp
    omega
  have hVL:V'∉L:=by
    intro h
    obtain ⟨z,hz,hVz,huniq⟩:=leafRoot V' h
    have he:q=Y:=(huniq q hqV.symm).trans (huniq Y hVY).symm
    rw [←he,SimpleGraph.dist_self] at hYq
    omega
  have hUV:T.dist U V'=3:=SeedTree.adjacent_root_opposite_neighbors_far T hT p q U V' hpq hpU hqV hUq hVp
  have hUVne:U≠V':=fun h=>by rw [h,SimpleGraph.dist_self] at hUV; omega
  have hM8:Fintype.card M.supp=8:=by omega
  have hW6:W.card=6:=by
    have h:=card_erase_of_mem (s:=(univ:Finset M.supp).erase p) (a:=q) (by simp [hpq.ne.symm])
    change W.card=((univ:Finset M.supp).erase p).card-1 at h
    rw [card_erase_of_mem (mem_univ _),card_univ,hM8] at h
    omega
  have hN4:N.card=4:=by
    have h:=card_sdiff_add_card_eq_card (filter_subset (fun x=>T.Adj p x∨T.Adj q x) W)
    change O.card+N.card=W.card at h
    omega
  have hNL:N\L={U,V'}:=by
    have hsub:({U,V'}:Finset M.supp)⊆N\L:=by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact mem_sdiff.mpr ⟨hUN,hUL⟩
      · exact mem_sdiff.mpr ⟨hVN,hVL⟩
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [card_sdiff_of_subset (filter_subset _ _),card_pair hUVne]
    change N.card-L.card≤2
    omega
  have hMmem (t:V) (hta:t≠a) (htb:t≠b) (htv:t≠v):t∈M.supp:=by
    have hvc:v∈C:=by
      have hva:G.Adj v a:=(G.mem_neighborFinset _ _).mp (by rw [hv]; simp)
      have hvb:G.Adj v b:=(G.mem_neighborFinset _ _).mp (by rw [hv]; simp)
      exact mem_inter.mpr ⟨mem_erase.mpr ⟨hvb.ne,(G.mem_neighborFinset a v).mpr hva.symm⟩,mem_erase.mpr ⟨hva.ne,(G.mem_neighborFinset b v).mpr hvb.symm⟩⟩
    have hC:C={v}:=(eq_of_subset_of_card_le (singleton_subset_iff.mpr hvc) (by simp [hC1])).symm
    have hm:t∈M.supp.toFinset:=by
      rw [hM,hC]
      exact mem_sdiff.mpr ⟨by simp [outside,hta,htb],by simpa using htv⟩
    exact Set.mem_toFinset.mp hm
  have hFv:F.neighborFinset v={r,s}:=by
    apply (eq_of_subset_of_card_le (show {r,s}⊆F.neighborFinset v by rw [←hrs]; exact hR) ?_).symm
    rw [card_pair hrsne,F.card_neighborFinset_eq_degree,hf]
  have hvr:v≠r:=fun h=>hVnot p h.symm
  have hvs:v≠s:=fun h=>hVnot q h.symm
  have hva:G.Adj v a:=(G.mem_neighborFinset _ _).mp (by rw [hv]; simp)
  have hvb:G.Adj v b:=(G.mem_neighborFinset _ _).mp (by rw [hv]; simp)
  have hnFa:¬F.Adj r a:=by
    intro h
    have hm:a∈F.neighborFinset r:=(F.mem_neighborFinset _ _).mpr h
    rw [hFr,mem_insert,mem_singleton] at hm
    exact hm.elim hva.ne.symm (hMhub Y).1.symm
  have hnFb:¬F.Adj r b:=by
    intro h
    have hm:b∈F.neighborFinset r:=(F.mem_neighborFinset _ _).mpr h
    rw [hFr,mem_insert,mem_singleton] at hm
    exact hm.elim hvb.ne.symm (hMhub Y).2.symm
  have hnSa:¬F.Adj s a:=by
    intro h
    have hm:a∈F.neighborFinset s:=(F.mem_neighborFinset _ _).mpr h
    rw [hFs,mem_insert,mem_singleton] at hm
    exact hm.elim hva.ne.symm (hMhub X).1.symm
  have hnSb:¬F.Adj s b:=by
    intro h
    have hm:b∈F.neighborFinset s:=(F.mem_neighborFinset _ _).mpr h
    rw [hFs,mem_insert,mem_singleton] at hm
    exact hm.elim hvb.ne.symm (hMhub X).2.symm
  obtain ⟨⟨pa,hpa,hrpa⟩,pb,hpb,hrpb⟩:=full_residual_wings G F hseed a b r hr hnFa hnFb hPure
  obtain ⟨⟨qa,hqa,hsqa⟩,qb,hqb,hsqb⟩:=full_residual_wings G F hseed a b s hs hnSa hnSb hPure
  have wingM (t:V) (ht:t∈wing G a b∨t∈wing G b a):t∈M.supp:=by
    rcases ht with ha|hb
    · obtain ⟨hta,htb,htA,htB⟩:=wing_mem G a b t ha
      exact hMmem t hta htb (fun h=>htB (h ▸ hvb))
    · obtain ⟨htb,hta,htB,htA⟩:=wing_mem G b a t hb
      exact hMmem t hta htb (fun h=>htA (h ▸ hva))
  let PA:M.supp:=⟨pa,wingM pa (Or.inl hpa)⟩
  let PB:M.supp:=⟨pb,wingM pb (Or.inr hpb)⟩
  let QA:M.supp:=⟨qa,wingM qa (Or.inl hqa)⟩
  let QB:M.supp:=⟨qb,wingM qb (Or.inr hqb)⟩
  have hPPA:T.Adj p PA:=HAdj hrpa hra hrb (hMhub PA).1 (hMhub PA).2
  have hPPB:T.Adj p PB:=HAdj hrpb hra hrb (hMhub PB).1 (hMhub PB).2
  have hQQA:T.Adj q QA:=HAdj hsqa hsa hsb (hMhub QA).1 (hMhub QA).2
  have hQQB:T.Adj q QB:=HAdj hsqb hsa hsb (hMhub QB).1 (hMhub QB).2
  have wingNotRoot (t:M.supp) (ht:t.val∈wing G a b∨t.val∈wing G b a):t≠p∧t≠q:=by
    rcases ht with h|h
    · have hh: G.Adj t.val a:=(wing_mem G a b t.val h).2.2.1
      exact ⟨fun h=>hrA ((show t.val=r from congrArg Subtype.val h) ▸ hh),fun h=>hsA ((show t.val=s from congrArg Subtype.val h) ▸ hh)⟩
    · have hh: G.Adj t.val b:=(wing_mem G b a t.val h).2.2.1
      exact ⟨fun h=>hrB ((show t.val=r from congrArg Subtype.val h) ▸ hh),fun h=>hsB ((show t.val=s from congrArg Subtype.val h) ▸ hh)⟩
  have wingN (t:M.supp) (ht:t.val∈wing G a b∨t.val∈wing G b a) (hd:T.Adj p t∨T.Adj q t):t∈N:=by
    obtain ⟨hp,hq⟩:=wingNotRoot t ht
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hq,mem_erase.mpr ⟨hp,mem_univ _⟩⟩,hd⟩
  have mixed (hXA:X.val∈wing G a b) (hYB:Y.val∈wing G b a):False:=by
    have hFXY:=cross_wing_far_in_tree G F hseed a b r X Y hXA hYB hXYfar
    have hFX:=full s Y.val X.val (fun h=> (wingNotRoot Y (Or.inr hYB)).2 (Subtype.ext h.symm)) hFsX.symm hFXY
    have hFY:=full r X.val Y.val (fun h=> (wingNotRoot X (Or.inl hXA)).1 (Subtype.ext h.symm)) hFrY.symm hFXY.symm
    have hLB0:LB.card=0:=by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro Z hz
      have hzL:Z∈L:=(mem_filter.mp hz).1
      have hzB:Z.val∈wing G b a:=(mem_filter.mp hz).2
      have hF:=cross_wing_far_in_tree G F hseed a b r X Z hXA hzB (outerLeafFar X Z hXO hzL)
      have hm:Z.val∈F.neighborFinset X.val:=(F.mem_neighborFinset _ _).mpr hF
      rw [hFX,mem_insert,mem_singleton] at hm
      rcases hm with h|h
      · exact (wingNotRoot Z (Or.inr hzB)).2 (Subtype.ext h)
      · exact (mem_sdiff.mp hYO).2 ((show Z=Y from Subtype.ext h) ▸ (mem_filter.mp hzL).1)
    have hLA0:LA.card=0:=by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro Z hz
      have hzL:Z∈L:=(mem_filter.mp hz).1
      have hzA:Z.val∈wing G a b:=(mem_filter.mp hz).2
      have hF:=cross_wing_far_in_tree G F hseed a b r Z Y hzA hYB (by rw [SimpleGraph.dist_comm]; exact outerLeafFar Y Z hYO hzL)
      have hm:Z.val∈F.neighborFinset Y.val:=(F.mem_neighborFinset _ _).mpr hF.symm
      rw [hFY,mem_insert,mem_singleton] at hm
      rcases hm with h|h
      · exact (wingNotRoot Z (Or.inl hzA)).1 (Subtype.ext h)
      · have hZ:Z=X:=Subtype.ext h
        exact (mem_sdiff.mp hXO).2 (hZ ▸ (mem_filter.mp hzL).1)
    omega
  have mixed' (hXB:X.val∈wing G b a) (hYA:Y.val∈wing G a b):False:=by
    have hFYX:=cross_wing_far_in_tree G F hseed a b r Y X hYA hXB (by rw [SimpleGraph.dist_comm]; exact hXYfar)
    have hFX:=full s Y.val X.val (fun h=> (wingNotRoot Y (Or.inl hYA)).2 (Subtype.ext h.symm)) hFsX.symm hFYX.symm
    have hFY:=full r X.val Y.val (fun h=> (wingNotRoot X (Or.inr hXB)).1 (Subtype.ext h.symm)) hFrY.symm hFYX
    have hLA0:LA.card=0:=by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro Z hz
      have hzL:Z∈L:=(mem_filter.mp hz).1
      have hzA:Z.val∈wing G a b:=(mem_filter.mp hz).2
      have hF:=cross_wing_far_in_tree G F hseed a b r Z X hzA hXB (by rw [SimpleGraph.dist_comm]; exact outerLeafFar X Z hXO hzL)
      have hm:Z.val∈F.neighborFinset X.val:=(F.mem_neighborFinset _ _).mpr hF.symm
      rw [hFX,mem_insert,mem_singleton] at hm
      rcases hm with h|h
      · exact (wingNotRoot Z (Or.inl hzA)).2 (Subtype.ext h)
      · have hZ:Z=Y:=Subtype.ext h
        exact (mem_sdiff.mp hYO).2 (hZ ▸ (mem_filter.mp hzL).1)
    have hLB0:LB.card=0:=by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro Z hz
      have hzL:Z∈L:=(mem_filter.mp hz).1
      have hzB:Z.val∈wing G b a:=(mem_filter.mp hz).2
      have hF:=cross_wing_far_in_tree G F hseed a b r Y Z hYA hzB (outerLeafFar Y Z hYO hzL)
      have hm:Z.val∈F.neighborFinset Y.val:=(F.mem_neighborFinset _ _).mpr hF
      rw [hFY,mem_insert,mem_singleton] at hm
      rcases hm with h|h
      · exact (wingNotRoot Z (Or.inr hzB)).1 (Subtype.ext h)
      · have hZ:Z=X:=Subtype.ext h
        exact (mem_sdiff.mp hXO).2 (hZ ▸ (mem_filter.mp hzL).1)
    omega
  have sameA (hXA:X.val∈wing G a b) (hYA:Y.val∈wing G a b):False:=by
    have hLB0:=bothA X Y hXO hYO hXY hXA hYA
    have hLBempty:LB=∅:=card_eq_zero.mp hLB0
    have onlyB (Z:M.supp) (hZB:Z.val∈wing G b a):Z=U∨Z=V':=by
      obtain ⟨hp,hq⟩:=wingNotRoot Z (Or.inr hZB)
      have hZW:Z∈W:=mem_erase.mpr ⟨hq,mem_erase.mpr ⟨hp,mem_univ _⟩⟩
      have hZL:Z∉L:=fun h=>by have hm:Z∈LB:=mem_filter.mpr ⟨h,hZB⟩; rw [hLBempty] at hm; exact notMem_empty _ hm
      have hZN:Z∈N:=by
        by_contra h
        have hm:Z∈O:=mem_sdiff.mpr ⟨hZW,h⟩
        rw [hOeq,mem_insert,mem_singleton] at hm
        rcases hm with h|h
        · exact (mem_sdiff.mp hXA).2 ((mem_sdiff.mp (h ▸ hZB)).1)
        · exact (mem_sdiff.mp hYA).2 ((mem_sdiff.mp (h ▸ hZB)).1)
      have hm:Z∈N\L:=mem_sdiff.mpr ⟨hZN,hZL⟩
      rw [hNL,mem_insert,mem_singleton] at hm
      exact hm
    have hpB:PB=U:=by
      rcases onlyB PB hpb with h|h
      · exact h
      · have hh:T.Adj p V':=h ▸ hPPB
        have h1:=SimpleGraph.dist_eq_one_iff_adj.mpr hh
        have h2:=SimpleGraph.dist_eq_one_iff_adj.mpr hqV
        have h3:=SimpleGraph.dist_eq_one_iff_adj.mpr hpq
        have hstep:=hT.dist_eq_dist_add_one_of_adj p hqV
        omega
    have hqB:QB=V':=by
      rcases onlyB QB hqb with h|h
      · have hh:T.Adj q U:=h ▸ hQQB
        have h1:=SimpleGraph.dist_eq_one_iff_adj.mpr hh
        have h2:=SimpleGraph.dist_eq_one_iff_adj.mpr hpU
        have h3:=SimpleGraph.dist_eq_one_iff_adj.mpr hpq
        have hstep:=hT.dist_eq_dist_add_one_of_adj p hh
        omega
      · exact h
    have hUB:U.val∈wing G b a:=hpB ▸ hpb
    have hVB:V'.val∈wing G b a:=hqB ▸ hqb
    have hPAq:PA≠q:=(wingNotRoot PA (Or.inl hpa)).2
    have hQAp:QA≠p:=(wingNotRoot QA (Or.inl hqa)).1
    have hUQAfar:2<T.dist U QA:=by
      have hh:=SeedTree.adjacent_root_opposite_neighbors_far T hT p q U QA hpq hpU hQQA hUq hQAp
      omega
    have hPAVfar:2<T.dist PA V':=by
      have hh:=SeedTree.adjacent_root_opposite_neighbors_far T hT p q PA V' hpq hPPA hqV hPAq hVp
      omega
    have hUY:F.Adj U.val Y.val:=(cross_wing_far_in_tree G F hseed a b r Y U hYA hUB (by rw [SimpleGraph.dist_comm]; exact hUYfar)).symm
    have hUQA:F.Adj U.val QA.val:=(cross_wing_far_in_tree G F hseed a b r QA U hqa hUB (by rw [SimpleGraph.dist_comm]; exact hUQAfar)).symm
    have hVX:F.Adj V'.val X.val:=(cross_wing_far_in_tree G F hseed a b r X V' hXA hVB (by rw [SimpleGraph.dist_comm]; exact hVXfar)).symm
    have hVPA:F.Adj V'.val PA.val:=(cross_wing_far_in_tree G F hseed a b r PA V' hpa hVB hPAVfar).symm
    have hYQA:Y.val≠QA.val:=fun h=>(mem_sdiff.mp hYO).2 ((Subtype.ext h: Y=QA).symm ▸ wingN QA (Or.inl hqa) (Or.inr hQQA))
    have hXPA:X.val≠PA.val:=fun h=>(mem_sdiff.mp hXO).2 ((Subtype.ext h:X=PA).symm ▸ wingN PA (Or.inl hpa) (Or.inl hPPA))
    have hFU:=full Y.val QA.val U.val hYQA hUY hUQA
    have hFV:=full X.val PA.val V'.val hXPA hVX hVPA
    have hsub:F.neighborFinset a⊆{b}:=by
      intro t ht
      have hFt:F.Adj a t:=(F.mem_neighborFinset _ _).mp ht
      have hta:t≠a:=hFt.ne.symm
      by_cases htb:t=b
      · simp [htb]
      by_cases htv:t=v
      · exact (hdis _ _ hFt (htv ▸ hva.symm)).elim
      by_cases htr:t=r
      · exact (hnFa (htr ▸ hFt.symm)).elim
      by_cases hts:t=s
      · exact (hnSa (hts ▸ hFt.symm)).elim
      let Z:M.supp:=⟨t,hMmem t hta htb htv⟩
      have hZp:Z≠p:=fun h=>htr (congrArg Subtype.val h)
      have hZq:Z≠q:=fun h=>hts (congrArg Subtype.val h)
      rcases hwing Z hZp hZq with h|h
      · exact (hdis _ _ hFt (wing_mem G a b Z.val h).2.2.1.symm).elim
      · rcases onlyB Z h with h|h
        · have hm:a∈F.neighborFinset U.val:=(F.mem_neighborFinset _ _).mpr ((congrArg Subtype.val h) ▸ hFt.symm)
          rw [hFU,mem_insert,mem_singleton] at hm
          exact (hm.elim (hMhub Y).1.symm (hMhub QA).1.symm).elim
        · have hm:a∈F.neighborFinset V'.val:=(F.mem_neighborFinset _ _).mpr ((congrArg Subtype.val h) ▸ hFt.symm)
          rw [hFV,mem_insert,mem_singleton] at hm
          exact (hm.elim (hMhub X).1.symm (hMhub PA).1.symm).elim
    have hh:=card_le_card hsub
    rw [F.card_neighborFinset_eq_degree,hf,card_singleton] at hh
    omega
  have sameB (hXB:X.val∈wing G b a) (hYB:Y.val∈wing G b a):False:=by
    have hLA0:=bothB X Y hXO hYO hXY hXB hYB
    have hLAempty:LA=∅:=card_eq_zero.mp hLA0
    have onlyA (Z:M.supp) (hZA:Z.val∈wing G a b):Z=U∨Z=V':=by
      obtain ⟨hp,hq⟩:=wingNotRoot Z (Or.inl hZA)
      have hZW:Z∈W:=mem_erase.mpr ⟨hq,mem_erase.mpr ⟨hp,mem_univ _⟩⟩
      have hZL:Z∉L:=fun h=>by have hm:Z∈LA:=mem_filter.mpr ⟨h,hZA⟩; rw [hLAempty] at hm; exact notMem_empty _ hm
      have hZN:Z∈N:=by
        by_contra h
        have hm:Z∈O:=mem_sdiff.mpr ⟨hZW,h⟩
        rw [hOeq,mem_insert,mem_singleton] at hm
        rcases hm with h|h
        · exact (mem_sdiff.mp hXB).2 ((mem_sdiff.mp (h ▸ hZA)).1)
        · exact (mem_sdiff.mp hYB).2 ((mem_sdiff.mp (h ▸ hZA)).1)
      have hm:Z∈N\L:=mem_sdiff.mpr ⟨hZN,hZL⟩
      rw [hNL,mem_insert,mem_singleton] at hm
      exact hm
    have hpA:PA=U:=by
      rcases onlyA PA hpa with h|h
      · exact h
      · have hh:T.Adj p V':=h ▸ hPPA
        have h1:=SimpleGraph.dist_eq_one_iff_adj.mpr hh
        have h2:=SimpleGraph.dist_eq_one_iff_adj.mpr hqV
        have h3:=SimpleGraph.dist_eq_one_iff_adj.mpr hpq
        have hstep:=hT.dist_eq_dist_add_one_of_adj p hqV
        omega
    have hqA:QA=V':=by
      rcases onlyA QA hqa with h|h
      · have hh:T.Adj q U:=h ▸ hQQA
        have h1:=SimpleGraph.dist_eq_one_iff_adj.mpr hh
        have h2:=SimpleGraph.dist_eq_one_iff_adj.mpr hpU
        have h3:=SimpleGraph.dist_eq_one_iff_adj.mpr hpq
        have hstep:=hT.dist_eq_dist_add_one_of_adj p hh
        omega
      · exact h
    have hUA:U.val∈wing G a b:=hpA ▸ hpa
    have hVA:V'.val∈wing G a b:=hqA ▸ hqa
    have hPBq:PB≠q:=(wingNotRoot PB (Or.inr hpb)).2
    have hQBp:QB≠p:=(wingNotRoot QB (Or.inr hqb)).1
    have hUQBfar:2<T.dist U QB:=by
      have hh:=SeedTree.adjacent_root_opposite_neighbors_far T hT p q U QB hpq hpU hQQB hUq hQBp
      omega
    have hPBVfar:2<T.dist PB V':=by
      have hh:=SeedTree.adjacent_root_opposite_neighbors_far T hT p q PB V' hpq hPPB hqV hPBq hVp
      omega
    have hUY:F.Adj U.val Y.val:=cross_wing_far_in_tree G F hseed a b r U Y hUA hYB hUYfar
    have hUQB:F.Adj U.val QB.val:=cross_wing_far_in_tree G F hseed a b r U QB hUA hqb hUQBfar
    have hVX:F.Adj V'.val X.val:=cross_wing_far_in_tree G F hseed a b r V' X hVA hXB hVXfar
    have hVPB:F.Adj V'.val PB.val:=cross_wing_far_in_tree G F hseed a b r V' PB hVA hpb (by rw [SimpleGraph.dist_comm]; exact hPBVfar)
    have hYQB:Y.val≠QB.val:=fun h=>(mem_sdiff.mp hYO).2 ((Subtype.ext h: Y=QB).symm ▸ wingN QB (Or.inr hqb) (Or.inr hQQB))
    have hXPB:X.val≠PB.val:=fun h=>(mem_sdiff.mp hXO).2 ((Subtype.ext h:X=PB).symm ▸ wingN PB (Or.inr hpb) (Or.inl hPPB))
    have hFU:=full Y.val QB.val U.val hYQB hUY hUQB
    have hFV:=full X.val PB.val V'.val hXPB hVX hVPB
    have hsub:F.neighborFinset b⊆{a}:=by
      intro t ht
      have hFt:F.Adj b t:=(F.mem_neighborFinset _ _).mp ht
      have htb:t≠b:=hFt.ne.symm
      by_cases hta:t=a
      · simp [hta]
      by_cases htv:t=v
      · exact (hdis _ _ hFt (htv ▸ hvb.symm)).elim
      by_cases htr:t=r
      · exact (hnFb (htr ▸ hFt.symm)).elim
      by_cases hts:t=s
      · exact (hnSb (hts ▸ hFt.symm)).elim
      let Z:M.supp:=⟨t,hMmem t hta htb htv⟩
      have hZp:Z≠p:=fun h=>htr (congrArg Subtype.val h)
      have hZq:Z≠q:=fun h=>hts (congrArg Subtype.val h)
      rcases hwing Z hZp hZq with h|h
      · rcases onlyA Z h with h|h
        · have hm:b∈F.neighborFinset U.val:=(F.mem_neighborFinset _ _).mpr ((congrArg Subtype.val h) ▸ hFt.symm)
          rw [hFU,mem_insert,mem_singleton] at hm
          exact (hm.elim (hMhub Y).2.symm (hMhub QB).2.symm).elim
        · have hm:b∈F.neighborFinset V'.val:=(F.mem_neighborFinset _ _).mpr ((congrArg Subtype.val h) ▸ hFt.symm)
          rw [hFV,mem_insert,mem_singleton] at hm
          exact (hm.elim (hMhub X).2.symm (hMhub PB).2.symm).elim
      · exact (hdis _ _ hFt (wing_mem G b a Z.val h).2.2.1.symm).elim
    have hh:=card_le_card hsub
    rw [F.card_neighborFinset_eq_degree,hf,card_singleton] at hh
    omega
  rcases ow X hXO with ha|hb <;> rcases ow Y hYO with hya|hyb
  · exact sameA ha hya
  · exact mixed ha hyb
  · exact mixed' hb hya
  · exact sameB hb hyb
#print axioms twoFactor_common_one_adjacent_final
end SeedTwoHub
