import MidALeaf
open scoped BigOperators
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_mid_A_impossible (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
 (hn:8≤Fintype.card V)
 (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
 (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
 (hf:∀ v,F.degree v=2)
 (he:G.edgeFinset.card+7≤2*Fintype.card V)
 (v a b r s w:V) (hab:a≠b) (hv:G.neighborFinset v={a,b}) (hab0:¬G.Adj a b)
 (hR:residual G a b⊆F.neighborFinset v) (hrs:residual G a b={r,s}) (hrsne:r≠s)
 (hC1:(common G a b).card=1) (hwA:w∈wing G a b)
 (hrw:G.Adj r w) (hsw:G.Adj s w) : False := by
  classical
  obtain ⟨hR2,_,_,hPure,z,hz,hT0,hM0⟩:=twoFactor_anchor_tree_general G F hn hseed hdis hf he v a b hab hv hab0 hR
  let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
  have hr:r∈residual G a b:=by rw [hrs]; simp
  have hs:s∈residual G a b:=by rw [hrs]; simp
  have hzr:=residual_connected G F 2 hseed (fun x=>le_of_eq (hf x)) (by omega) a b z r hab hz hr
  change H.connectedComponentMk z=H.connectedComponentMk r at hzr
  let M:=H.connectedComponentMk r
  let T:=H.induce M.supp
  have hT:T.IsTree:=by change (H.induce (H.connectedComponentMk z).supp).IsTree at hT0; rw [hzr] at hT0; exact hT0
  have hM:M.supp.toFinset=outside a b\common G a b:=by change (H.connectedComponentMk z).supp.toFinset=_ at hM0; rw [hzr] at hM0; exact hM0
  obtain ⟨hra,hrb,hrA,hrB⟩:=residual_mem G a b r hr
  obtain ⟨hsa,hsb,hsA,hsB⟩:=residual_mem G a b s hs
  obtain ⟨hwa,hwb,hwAdjA,hwAdjB⟩:=wing_mem G a b w hwA
  have hva:G.Adj v a:=(G.mem_neighborFinset _ _).mp (by rw [hv]; simp)
  have hvb:G.Adj v b:=(G.mem_neighborFinset _ _).mp (by rw [hv]; simp)
  have hvC:v∈common G a b:=mem_inter.mpr ⟨mem_erase.mpr ⟨hvb.ne,(G.mem_neighborFinset a v).mpr hva.symm⟩,mem_erase.mpr ⟨hva.ne,(G.mem_neighborFinset b v).mpr hvb.symm⟩⟩
  have hC:common G a b={v}:=eq_of_subset_of_card_le (show {v}⊆common G a b from singleton_subset_iff.mpr hvC) (by simp [hC1]) |>.symm
  have hMmem (x:V) (hxa:x≠a) (hxb:x≠b) (hxv:x≠v):x∈M.supp:=by
    have hh:x∈M.supp.toFinset:=by rw [hM,hC]; exact mem_sdiff.mpr ⟨by simp [outside,hxa,hxb],by simpa using hxv⟩
    exact Set.mem_toFinset.mp hh
  have hMnot (x:M.supp):x.val≠a∧x.val≠b∧x.val≠v:=by
    have hh:x.val∈M.supp.toFinset:=Set.mem_toFinset.mpr x.property
    rw [hM,hC] at hh
    simpa [outside,and_assoc,and_left_comm,and_comm] using hh
  have hrv:r≠v:=fun h=>hrA (h ▸ hva)
  have hsv:s≠v:=fun h=>hsA (h ▸ hva)
  have hwv:w≠v:=fun h=>hwAdjB (h ▸ hvb)
  let p:M.supp:=⟨r,rfl⟩
  let q:M.supp:=⟨s,hMmem s hsa hsb hsv⟩
  let c:M.supp:=⟨w,hMmem w hwa hwb hwv⟩
  have hpq:p≠q:=fun h=>hrsne (congrArg Subtype.val h)
  have HAdj:∀ {x y:V},G.Adj x y→x≠a→x≠b→y≠a→y≠b→H.Adj x y:=by
    intro x y h hxa hxb hya hyb
    exact SimpleGraph.deleteIncidenceSet_adj.mpr ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨h,hxa,hya⟩,hxb,hyb⟩
  have GAdj:∀ {x y:M.supp},T.Adj x y→G.Adj x.val y.val:=fun h=>(SimpleGraph.deleteIncidenceSet_adj.mp (SimpleGraph.deleteIncidenceSet_adj.mp (show H.Adj _ _ from h)).1).1
  have matchAdj:∀ x y:M.supp,G.Adj x.val y.val→T.Adj x y:=fun x y h=>HAdj h (hMnot x).1 (hMnot x).2.1 (hMnot y).1 (hMnot y).2.1
  have hpc:T.Adj p c:=HAdj hrw hra hrb hwa hwb
  have hqc:T.Adj q c:=HAdj hsw hsa hsb hwa hwb
  have hFarToF (z x:M.supp) (hz:z.val∈residual G a b) (hd:2<T.dist z x):F.Adj z.val x.val:=by
    by_contra hF
    have hzx:z.val≠x.val:=fun h=>by have he:z=x:=Subtype.ext h; rw [he,SimpleGraph.dist_self] at hd; omega
    obtain ⟨hza,hzb,hzA,hzB⟩:=residual_mem G a b z.val hz
    rcases hseed z.val x.val hzx hF with h|⟨t,h1,h2⟩
    · have hh:=matchAdj z x h
      have hdist:=SimpleGraph.dist_eq_one_iff_adj.mpr hh
      omega
    · have hta:t≠a:=fun h=>hzA (h ▸ h1)
      have htb:t≠b:=fun h=>hzB (h ▸ h1)
      have hh1:=HAdj h1 hza hzb hta htb
      have hh2:=HAdj h2 hta htb (hMnot x).1 (hMnot x).2.1
      let t':M.supp:=⟨t,(M.mem_supp_congr_adj hh1).mp z.property⟩
      have t1:T.Adj z t':=hh1
      have t2:T.Adj t' x:=hh2
      have hdist:=T.dist_le (SimpleGraph.Walk.cons t1 (SimpleGraph.Walk.cons t2 SimpleGraph.Walk.nil))
      simp at hdist
      omega
  have hdistpq:T.dist p q=2:=by
    have hpos:=hT.connected.pos_dist_of_ne hpq
    have hbnd:=T.dist_le (SimpleGraph.Walk.cons hpc (SimpleGraph.Walk.cons hqc.symm SimpleGraph.Walk.nil))
    simp at hbnd
    have hpar:=SeedTree.tree_dist_parity_walk T hT p (SimpleGraph.Walk.cons hpc (SimpleGraph.Walk.cons hqc.symm SimpleGraph.Walk.nil))
    simp [SimpleGraph.dist_self] at hpar
    omega
  have extraFar (x:M.supp) (hx:T.Adj p x) (hxc:x≠c):F.Adj s x.val:=by
    have hstep:=hT.dist_eq_dist_add_one_of_adj q hx
    have hdc:T.dist q c=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hqc
    have hdp:T.dist q p=2:=by rw [SimpleGraph.dist_comm]; exact hdistpq
    have hd:2<T.dist q x:=by
      by_contra! hn
      have hEq:=SeedTree.unique_closer_neighbor T hT q p x c hx.symm hpc.symm (by omega) (by omega)
      exact hxc hEq
    exact hFarToF q x hs hd
  have extraFar' (x:M.supp) (hx:T.Adj q x) (hxc:x≠c):F.Adj r x.val:=by
    have hstep:=hT.dist_eq_dist_add_one_of_adj p hx
    have hdc:T.dist p c=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hpc
    have hd:2<T.dist p x:=by
      by_contra! hn
      have hEq:=SeedTree.unique_closer_neighbor T hT p q x c hx.symm hqc.symm (by omega) (by omega)
      exact hxc hEq
    exact hFarToF p x hr hd
  have hFv:F.neighborFinset v={r,s}:=by
    apply (eq_of_subset_of_card_le (show {r,s}⊆F.neighborFinset v by rw [←hrs]; exact hR) ?_).symm
    rw [card_pair hrsne,F.card_neighborFinset_eq_degree,hf]
  have full (x y t:V) (hxy:x≠y) (h1:F.Adj t x) (h2:F.Adj t y):F.neighborFinset t={x,y}:=by
    have hsub:({x,y}:Finset V)⊆F.neighborFinset t:=by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact (F.mem_neighborFinset _ _).mpr h1
      · exact (F.mem_neighborFinset _ _).mpr h2
    apply (eq_of_subset_of_card_le hsub ?_).symm
    rw [card_pair hxy,F.card_neighborFinset_eq_degree,hf]
  have hFrv:F.Adj r v:=((F.mem_neighborFinset v r).mp (hR hr)).symm
  have hFsv:F.Adj s v:=((F.mem_neighborFinset v s).mp (hR hs)).symm
  have houter (x:M.supp) (h:2≤T.dist x c):F.Adj r x.val∨F.Adj s x.val:=by
    have hnot:¬(T.dist x p≤2∧T.dist x q≤2):=by
      intro hh
      have hh':=SeedTree.radius_two_midpoint T hT p q c x hpq hpc hqc hh.1 hh.2
      omega
    have hor:2<T.dist p x∨2<T.dist q x:=by
      rw [SimpleGraph.dist_comm (u:=p) (v:=x),SimpleGraph.dist_comm (u:=q) (v:=x)]
      omega
    exact hor.elim (fun h=>Or.inl (hFarToF p x hr h)) (fun h=>Or.inr (hFarToF q x hs h))
  have hnoBroot (t:M.supp) (ht:t.val∈residual G a b) (h:∀ x,T.Adj t x→x=c):F.Adj t.val b:=by
    have hno:∀ x∈wing G b a,¬G.Adj t.val x:=by
      intro x hx htx
      obtain ⟨hxb,hxa,hxB,hxA⟩:=wing_mem G b a x hx
      have hxv:x≠v:=fun h=>hxA (h ▸ hva)
      let X:M.supp:=⟨x,hMmem x hxa hxb hxv⟩
      have hX:X=c:=h X (matchAdj t X htx)
      have hEq:x=w:=congrArg Subtype.val hX
      exact hwAdjB (hEq ▸ hxB)
    have hsR:residual G b a=residual G a b:=by ext x; simp [residual,outside,and_comm,or_comm]
    exact residual_far_hub G F hseed b a t.val (hsR.symm ▸ ht) (fun z hz=>(hPure z (by simpa [common,inter_comm] using hz)).trans (pair_comm _ _)) hno
  by_cases hOnly:∀ x,G.Adj r x→x=w
  · exact twoFactor_mid_A_leaf_impossible G F hn hseed hdis hf he v a b r s w hab hv hab0 hR hrs hrsne hC1 hwA hrw hsw hOnly
  push Not at hOnly
  obtain ⟨x,hrx,hxw⟩:=hOnly
  have hxa:x≠a:=fun h=>hrA (h ▸ hrx)
  have hxb:x≠b:=fun h=>hrB (h ▸ hrx)
  have hxv:x≠v:=by
    intro h
    have hm:r∈G.neighborFinset v:=(G.mem_neighborFinset _ _).mpr (h ▸ hrx.symm)
    rw [hv,mem_insert,mem_singleton] at hm
    exact hm.elim hra hrb
  let X:M.supp:=⟨x,hMmem x hxa hxb hxv⟩
  have hpX:T.Adj p X:=matchAdj p X hrx
  have hXc:X≠c:=fun h=>hxw (congrArg Subtype.val h)
  have hFsr:=extraFar X hpX hXc
  have hFs:=full v X.val s (hMnot X).2.2.symm hFsv hFsr
  have hqExtra:∃ Y,T.Adj q Y∧Y≠c:=by
    by_contra! h
    have hFsb:=hnoBroot q hs h
    have hh:b∈F.neighborFinset s:=(F.mem_neighborFinset _ _).mpr hFsb
    rw [hFs,mem_insert,mem_singleton] at hh
    exact hh.elim hvb.ne.symm (hMnot X).2.1.symm
  obtain ⟨Y,hqY,hYc⟩:=hqExtra
  have hFrq:=extraFar' Y hqY hYc
  have hFr:=full v Y.val r (hMnot Y).2.2.symm hFrv hFrq
  have hrootWing (t:M.supp) (ht:t.val∈residual G a b) (hnb:¬F.Adj t.val b):∃ u∈wing G b a,G.Adj t.val u:=by
    by_contra! h
    have hsR:residual G b a=residual G a b:=by ext x; simp [residual,outside,and_comm,or_comm]
    exact hnb (residual_far_hub G F hseed b a t.val (hsR.symm ▸ ht) (fun z hz=>(hPure z (by simpa [common,inter_comm] using hz)).trans (pair_comm _ _)) h)
  have hFpb:¬F.Adj r b:=by
    intro h
    have hm:b∈F.neighborFinset r:=(F.mem_neighborFinset _ _).mpr h
    rw [hFr,mem_insert,mem_singleton] at hm
    exact hm.elim hvb.ne.symm (hMnot Y).2.1.symm
  have hFsb:¬F.Adj s b:=by
    intro h
    have hm:b∈F.neighborFinset s:=(F.mem_neighborFinset _ _).mpr h
    rw [hFs,mem_insert,mem_singleton] at hm
    exact hm.elim hvb.ne.symm (hMnot X).2.1.symm
  have hXwing:X.val∈wing G b a:=by
    obtain ⟨u,hu,hru⟩:=hrootWing p hr hFpb
    obtain ⟨hub,hua,huB,huA⟩:=wing_mem G b a u hu
    have huv:u≠v:=fun h=>huA (h ▸ hva)
    let U:M.supp:=⟨u,hMmem u hua hub huv⟩
    have hUc:U≠c:=fun h=>hwAdjB ((show u=w from congrArg Subtype.val h) ▸ huB)
    have hFu:=extraFar U (matchAdj p U hru) hUc
    have hm:u∈F.neighborFinset s:=(F.mem_neighborFinset _ _).mpr hFu
    rw [hFs,mem_insert,mem_singleton] at hm
    rcases hm with h|h
    · exact (huv h).elim
    · exact h ▸ hu
  have hYwing:Y.val∈wing G b a:=by
    obtain ⟨u,hu,hsu⟩:=hrootWing q hs hFsb
    obtain ⟨hub,hua,huB,huA⟩:=wing_mem G b a u hu
    have huv:u≠v:=fun h=>huA (h ▸ hva)
    let U:M.supp:=⟨u,hMmem u hua hub huv⟩
    have hUc:U≠c:=fun h=>hwAdjB ((show u=w from congrArg Subtype.val h) ▸ huB)
    have hFu:=extraFar' U (matchAdj q U hsu) hUc
    have hm:u∈F.neighborFinset r:=(F.mem_neighborFinset _ _).mpr hFu
    rw [hFr,mem_insert,mem_singleton] at hm
    rcases hm with h|h
    · exact (huv h).elim
    · exact h ▸ hu
  have hXdist:T.dist c X=2:=by
    have hstep:=hT.dist_eq_dist_add_one_of_adj c hpX
    have hpcD:T.dist c p=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hpc.symm
    have hpos:=hT.connected.pos_dist_of_ne hXc.symm
    omega
  have hYdist:T.dist c Y=2:=by
    have hstep:=hT.dist_eq_dist_add_one_of_adj c hqY
    have hqcD:T.dist c q=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hqc.symm
    have hpos:=hT.connected.pos_dist_of_ne hYc.symm
    omega
  have hOut (Z:M.supp) (h:2≤T.dist c Z):Z=X∨Z=Y:=by
    rcases houter Z (by rw [SimpleGraph.dist_comm]; exact h) with hF|hF
    · have hm:Z.val∈F.neighborFinset r:=(F.mem_neighborFinset _ _).mpr hF
      rw [hFr,mem_insert,mem_singleton] at hm
      exact hm.elim (fun h=>((hMnot Z).2.2 h).elim) (fun h=>Or.inr (Subtype.ext h))
    · have hm:Z.val∈F.neighborFinset s:=(F.mem_neighborFinset _ _).mpr hF
      rw [hFs,mem_insert,mem_singleton] at hm
      exact hm.elim (fun h=>((hMnot Z).2.2 h).elim) (fun h=>Or.inl (Subtype.ext h))
  have hXleaf (Z:M.supp) (h:T.Adj X Z):Z=p:=by
    have hstep:=hT.dist_eq_dist_add_one_of_adj c h
    have hpd:T.dist c p=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hpc.symm
    have hzd:T.dist c Z=1:=by
      by_contra hnot
      have h3:T.dist c Z=3:=by omega
      rcases hOut Z (by omega) with hh|hh
      · rw [hh,hXdist] at h3; omega
      · rw [hh,hYdist] at h3; omega
    exact SeedTree.unique_closer_neighbor T hT c X Z p h.symm hpX (by omega) (by omega)
  have hYleaf (Z:M.supp) (h:T.Adj Y Z):Z=q:=by
    have hstep:=hT.dist_eq_dist_add_one_of_adj c h
    have hqd:T.dist c q=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hqc.symm
    have hzd:T.dist c Z=1:=by
      by_contra hnot
      have h3:T.dist c Z=3:=by omega
      rcases hOut Z (by omega) with hh|hh
      · rw [hh,hXdist] at h3; omega
      · rw [hh,hYdist] at h3; omega
    exact SeedTree.unique_closer_neighbor T hT c Y Z q h.symm hqY (by omega) (by omega)
  have hXFa:F.Adj X.val a:=by
    apply wing_far_hub G F hseed b a X.val (fun h=>hab0 h.symm) hXwing (fun z hz=>(hPure z (by simpa [common,inter_comm] using hz)).trans (pair_comm _ _))
    intro z hz h
    obtain ⟨hza,hzb,hzA,hzB⟩:=wing_mem G a b z hz
    have hzv:z≠v:=fun h=>hzB (h ▸ hvb)
    let Z:M.supp:=⟨z,hMmem z hza hzb hzv⟩
    have hZ:=hXleaf Z (matchAdj X Z h)
    exact hrA ((show z=r from congrArg Subtype.val hZ) ▸ hzA)
  have hYFa:F.Adj Y.val a:=by
    apply wing_far_hub G F hseed b a Y.val (fun h=>hab0 h.symm) hYwing (fun z hz=>(hPure z (by simpa [common,inter_comm] using hz)).trans (pair_comm _ _))
    intro z hz h
    obtain ⟨hza,hzb,hzA,hzB⟩:=wing_mem G a b z hz
    have hzv:z≠v:=fun h=>hzB (h ▸ hvb)
    let Z:M.supp:=⟨z,hMmem z hza hzb hzv⟩
    have hZ:=hYleaf Z (matchAdj Y Z h)
    exact hsA ((show z=s from congrArg Subtype.val hZ) ▸ hzA)
  have hFX:=full s a X.val hsa hFsr.symm hXFa
  have hFY:=full r a Y.val hra hFrq.symm hYFa
  have hWsub:F.neighborFinset w⊆{b}:=by
    intro t ht
    have hFt:F.Adj w t:=(F.mem_neighborFinset _ _).mp ht
    by_cases ha:t=a
    · exact (hdis _ _ hFt (ha ▸ hwAdjA)).elim
    by_cases hb:t=b
    · simp [hb]
    by_cases hv':t=v
    · have hm:w∈F.neighborFinset v:=(F.mem_neighborFinset _ _).mpr (hv' ▸ hFt.symm)
      rw [hFv,mem_insert,mem_singleton] at hm
      exact (hm.elim hrw.ne.symm hsw.ne.symm).elim
    let Z:M.supp:=⟨t,hMmem t ha hb hv'⟩
    have hne:Z≠c:=fun h=>hFt.ne (congrArg Subtype.val h).symm
    have hpos:=hT.connected.pos_dist_of_ne hne.symm
    by_cases h1:T.dist c Z=1
    · exact (hdis _ _ hFt (GAdj (SimpleGraph.dist_eq_one_iff_adj.mp h1))).elim
    rcases hOut Z (by omega) with h|h
    · have hm:w∈F.neighborFinset X.val:=(F.mem_neighborFinset _ _).mpr ((congrArg Subtype.val h) ▸ hFt.symm)
      rw [hFX,mem_insert,mem_singleton] at hm
      exact (hm.elim hsw.ne.symm hwa).elim
    · have hm:w∈F.neighborFinset Y.val:=(F.mem_neighborFinset _ _).mpr ((congrArg Subtype.val h) ▸ hFt.symm)
      rw [hFY,mem_insert,mem_singleton] at hm
      exact (hm.elim hrw.ne.symm hwa).elim
  have hh:=card_le_card hWsub
  rw [F.card_neighborFinset_eq_degree,hf,card_singleton] at hh
  omega
#print axioms twoFactor_mid_A_impossible
end SeedTwoHub
