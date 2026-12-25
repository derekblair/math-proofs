import FarRootsGeneral
import AdjacentTreeLeafBound
open scoped BigOperators
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_common_two_adjacent (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:8≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2)
    (he:G.edgeFinset.card+7≤2*Fintype.card V)
    (a b v:V) (hab:a≠b) (hab0:¬G.Adj a b)
    (hv:G.neighborFinset v={a,b})
    (hC2:(common G a b).card=2)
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
  have full (z:V) (hz: z∈residual G a b):F.neighborFinset z=C:=by
    obtain ⟨hza,hzb,hzA,hzB⟩:=residual_mem G a b z hz
    have hsub:C⊆F.neighborFinset z:=by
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
  have hO:O.card=0:=by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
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
    rcases hor with hh|hh
    · have hF: x.val∈F.neighborFinset r:=(F.mem_neighborFinset _ _).mpr (hFarToF p x hr hxp.symm hh)
      rw [full r hr] at hF
      exact hNoCommon x hF
    · have hF: x.val∈F.neighborFinset s:=(F.mem_neighborFinset _ _).mpr (hFarToF q x hs hxq.symm hh)
      rw [full s hs] at hF
      exact hNoCommon x hF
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
  have hsize:=SeedTree.adjacent_root_leaf_bound T hT p q hpq
  change Fintype.card M.supp≤L.card+2*O.card+2 at hsize
  have hMcard:Nat.card M.supp≤6:=by rw [Nat.card_eq_fintype_card]; omega
  have hsub:C⊆outside a b:=fun x hx=>hubNeighbors_subset G a b (mem_inter.mp hx).1
  have hpart:=card_sdiff_add_card_eq_card hsub
  change (outside a b\C).card+C.card=(outside a b).card at hpart
  have hCard:M.supp.toFinset.card=Nat.card M.supp:=by rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card']
  change M.supp.toFinset=outside a b\C at hM
  rw [←hM,hCard] at hpart
  have hOut:=outside_card a b hab
  change C.card=2 at hC2
  omega
#print axioms twoFactor_common_two_adjacent
end SeedTwoHub
