import ShapeReduction1
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
noncomputable def leafSet (A:Fin n→Fin n→Bool):Finset (Fin n):=
    univ.filter (fun x=>GraphClassRows.d A x=1)
noncomputable def supportSet (A:Fin n→Fin n→Bool):Finset (Fin n):=
    univ.filter (fun y=>∃ l∈leafSet A,A l y=true)
noncomputable def coreSet (A:Fin n→Fin n→Bool):Finset (Fin n):=univ\leafSet A
noncomputable def coreW (A:Fin n→Fin n→Bool):Finset (Fin n):=coreSet A\supportSet A

theorem leaf_unique (A:Fin n→Fin n→Bool) {l:Fin n} (hl:l∈leafSet A) :
    ∃ y,∀ x,A l x=true↔x=y := by
  have hc:(nbr A l).card=1:=by rw [nbr_card]; exact (mem_filter.mp hl).2
  obtain ⟨y,hy⟩:=card_eq_one.mp hc
  refine ⟨y,?_⟩
  intro x
  have hh:x∈nbr A l↔x∈({y}:Finset (Fin n)):=by rw [hy]
  simpa [nbr] using hh
#print axioms leaf_unique

theorem support_saturation (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    {s:Fin n} (hsup:s∈supportSet A) :
    univ.filter (Q s)=nbr A s ∧ GraphClassRows.d A s=k := by
  obtain ⟨l,hlf,hls⟩:=(mem_filter.mp hsup).2
  obtain ⟨y,hy⟩:=leaf_unique A hlf
  have hyS:s=y:=(hy s).mp hls
  have hsat:=regular_leaf_support_saturated (s:=s) hs hl hAQ hQdeg hQloop hcover (fun x=>by rw [hy x,hyS])
  have hc:=congrArg Finset.card hsat.1
  rw [hQdeg,nbr_card] at hc
  exact ⟨hsat.1,hc.symm⟩
#print axioms support_saturation

theorem support_not_leaf (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:2≤k) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) :
    Disjoint (supportSet A) (leafSet A) := by
  apply Finset.disjoint_left.mpr
  intro s hsS hsL
  have hh:GraphClassRows.d A s=1:=(mem_filter.mp hsL).2
  have hh':GraphClassRows.d A s=k:=(support_saturation A Q hs hl hAQ hQdeg hQloop hcover hsS).2
  omega
#print axioms support_not_leaf

theorem supports_independent (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:2≤k) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) :
    ∀ s∈supportSet A,∀ t∈supportSet A,A s t=false := by
  intro s hsS t htS
  by_contra! h
  have hst:A s t=true:=by cases hh:A s t <;> simp_all
  have hsne:s≠t:=by intro he; subst t; rw [hl] at hst; contradiction
  obtain ⟨l,hlf,hlt⟩:=(mem_filter.mp htS).2
  obtain ⟨y,hy⟩:=leaf_unique A hlf
  have hyt:t=y:=(hy t).mp hlt
  have hyT:∀ x,A l x=true↔x=t:=by intro x; rw [hy x,hyt]
  have hsLeaf:s≠l:=fun he=>Finset.disjoint_left.mp (support_not_leaf A Q hk hs hl hAQ hQdeg hQloop hcover) hsS (he.symm ▸ hlf)
  have hsQ:univ.filter (Q s)=nbr A s:=(support_saturation A Q hs hl hAQ hQdeg hQloop hcover hsS).1
  have hls:=regular_leaf_support_saturated hs hl hAQ hQdeg hQloop hcover hyT
  have hsN:s∈(insert t (nbr A t)).erase l:=mem_erase.mpr ⟨hsLeaf,mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,by rw [hs]; exact hst⟩)⟩
  rw [←hls.2] at hsN
  have hQsl:Q s l:=(hQsym l s).mp (mem_filter.mp hsN).2
  have hmem:l∈univ.filter (Q s):=mem_filter.mpr ⟨mem_univ _,hQsl⟩
  rw [hsQ] at hmem
  have hsl:A s l=true:=(mem_filter.mp hmem).2
  have heq:s=t:=(hyT s).mp (by rw [hs]; exact hsl)
  exact hsne heq
#print axioms supports_independent
theorem leaf_adj_support {A:Fin n→Fin n→Bool} {x l:Fin n}
    (hs:∀ x y,A x y=A y x) (hl:l∈leafSet A) (hA:A x l=true) : x∈supportSet A:=by
  exact mem_filter.mpr ⟨mem_univ _,l,hl,by rwa [hs]⟩
#print axioms leaf_adj_support

theorem core_minimum_degree (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:2≤k) (hn:k+1<n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b) :
    ∀ x∈coreSet A,2≤(nbr A x∩coreSet A).card := by
  intro x hx
  have hxL:x∉leafSet A:=(mem_sdiff.mp hx).2
  have hxdeg:2≤GraphClassRows.d A x:=by
    have hh:=connected_positive hs hl (by omega) hconn x
    by_contra! h
    have h1:GraphClassRows.d A x=1:=by omega
    exact hxL (mem_filter.mpr ⟨mem_univ _,h1⟩)
  let N:=nbr A x∩coreSet A
  let T:=nbr A x∩leafSet A
  have hNdis:Disjoint N T:=by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    exact (mem_sdiff.mp (mem_inter.mp hy).2).2 (mem_inter.mp hy').2
  have hNT: N∪T=nbr A x:=by
    ext y
    simp only [N,T,coreSet,mem_union,mem_inter,mem_sdiff,mem_univ,true_and]
    tauto
  have hcard:=congrArg Finset.card hNT
  rw [card_union_of_disjoint hNdis,nbr_card] at hcard
  change 2≤N.card
  by_contra! h
  have hTne:T.Nonempty:=card_pos.mp (by omega)
  obtain ⟨l,hlT⟩:=hTne
  have hxS:x∈supportSet A:=leaf_adj_support hs (mem_inter.mp hlT).2 (mem_filter.mp (mem_inter.mp hlT).1).2
  have hsat:=support_saturation A Q hs hl hAQ hQdeg hQloop hcover hxS
  rw [hsat.2] at hcard
  have hleafT:∀ z∈T,∀ y,A z y=true↔y=x:=by
    intro z hz y
    obtain ⟨s,hs'⟩:=leaf_unique A (mem_inter.mp hz).2
    have hzx:A z x=true:=by rw [hs]; exact (mem_filter.mp (mem_inter.mp hz).1).2
    have hxs:x=s:=(hs' x).mp hzx
    rw [hs' y,hxs]
  by_cases hN0:N.card=0
  · let B:=insert x (nbr A x)
    have hclosed:∀ z∈B,∀ y,A z y=true→y∈B:=by
      intro z hz y hA
      rcases mem_insert.mp hz with rfl|hz
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hA⟩)
      · have hz':z∈N∪T:=by rw [hNT]; exact hz
        rcases mem_union.mp hz' with hzN|hzT
        · rw [card_eq_zero.mp hN0] at hzN
          simp at hzN
        · have hyx: y=x:=(hleafT z hzT y).mp hA
          rw [hyx]; exact mem_insert_self _ _
    have hreach:∀ z,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) x z→z∈B:=by
      intro z hz
      induction hz with
      | refl=>exact mem_insert_self _ _
      | @tail u v hxu huv ih=>exact hclosed u ih v ((edgeLabel_mem hs hl u v).mp huv)
    have hB:B=univ:=eq_univ_of_forall (fun z=>hreach z (hconn x z))
    have hxN':x∉nbr A x:=by simp [nbr,hl]
    have hBc:=congrArg Finset.card hB
    change (insert x (nbr A x)).card=univ.card at hBc
    rw [card_insert_of_notMem hxN',nbr_card,hsat.2,card_univ,Fintype.card_fin] at hBc
    omega
  · have hN1:N.card=1:=by omega
    obtain ⟨y,hy⟩:=card_eq_one.mp hN1
    have hyN:y∈N:=by rw [hy]; simp
    have hycore:y∈coreSet A:=(mem_inter.mp hyN).2
    have hyx:A y x=true:=by rw [hs]; exact (mem_filter.mp (mem_inter.mp hyN).1).2
    have hyne:y≠x:=by intro he; subst y; rw [hl] at hyx; contradiction
    have hyL:y∉leafSet A:=(mem_sdiff.mp hycore).2
    have hQsub:insert x T⊆univ.filter (Q y):=by
      intro z hz
      rcases mem_insert.mp hz with he|hz
      · subst z; exact mem_filter.mpr ⟨mem_univ _,hAQ y x hyx⟩
      · have hls:=regular_leaf_support_saturated (s:=x) hs hl hAQ hQdeg hQloop hcover (hleafT z hz)
        have hyT:y∈(insert x (nbr A x)).erase z:=by
          apply mem_erase.mpr
          refine ⟨fun he=>hyL (he.symm ▸ (mem_inter.mp hz).2),mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,by rw [hs]; exact hyx⟩)⟩
        rw [←hls.2] at hyT
        exact mem_filter.mpr ⟨mem_univ _,(hQsym z y).mp (mem_filter.mp hyT).2⟩
    have hxT:x∉T:=by simp [T,nbr,hl]
    have hQeq:univ.filter (Q y)=insert x T:=by
      apply (eq_of_subset_of_card_le hQsub _).symm
      rw [hQdeg,card_insert_of_notMem hxT]; omega
    have hyNb:nbr A y⊆{x}:=by
      intro z hz
      have hq:=hAQ y z (mem_filter.mp hz).2
      have hmem:z∈univ.filter (Q y):=mem_filter.mpr ⟨mem_univ _,hq⟩
      rw [hQeq] at hmem
      rcases mem_insert.mp hmem with he|he
      · exact mem_singleton.mpr he
      · have hzx:A z y=true:=by rw [hs]; exact (mem_filter.mp hz).2
        exact (hyne ((hleafT z he y).mp hzx)).elim
    have hycard:=card_le_card hyNb
    rw [nbr_card,card_singleton] at hycard
    have hpos:=connected_positive hs hl (by omega) hconn y
    exact hyL (mem_filter.mpr ⟨mem_univ _,by omega⟩)
#print axioms core_minimum_degree
theorem core_degree_excess (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:2≤k) (hn:k+1<n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b) :
    let C:=coreSet A
    let h:=fun x=>(nbr A x∩C).card-2
    n≤(edgeSet A).card ∧ 2*((edgeSet A).card-n)=∑ x∈C,h x := by
  let C:=coreSet A
  let L:=leafSet A
  let h:=fun x=>(nbr A x∩C).card-2
  have hCL:Disjoint C L:=by
    apply Finset.disjoint_left.mpr; intro x hx hy
    exact (mem_sdiff.mp hx).2 hy
  have hpart:C∪L=univ:=sdiff_union_of_subset (subset_univ _)
  have hcpart:=congrArg Finset.card hpart
  rw [card_union_of_disjoint hCL,card_univ,Fintype.card_fin] at hcpart
  have hMin:=core_minimum_degree A Q hk hn hs hl hAQ hQsym hQdeg hQloop hcover hconn
  have hLdeg:∀ x∈L,GraphClassRows.d A x=1:=fun x hx=>(mem_filter.mp hx).2
  have hLnb:∀ x∈L,nbr A x⊆C:=by
    intro x hx y hy
    have hyS:y∈supportSet A:=mem_filter.mpr ⟨mem_univ _,x,hx,(mem_filter.mp hy).2⟩
    exact mem_sdiff.mpr ⟨mem_univ _,fun h=>Finset.disjoint_left.mp (support_not_leaf A Q hk hs hl hAQ hQdeg hQloop hcover) hyS h⟩
  have hcross:=crossF_count C L hs
  have hLs: (∑ x∈L,(nbr A x∩C).card)=L.card:=by
    rw [sum_congr rfl (fun x hx=>by rw [inter_eq_left.mpr (hLnb x hx),nbr_card,hLdeg x hx])]
    simp
  rw [hLs] at hcross
  have hdegreeLocal:∀ x∈C,GraphClassRows.d A x=(nbr A x∩C).card+(nbr A x∩L).card:=by
    intro x hx
    have he:nbr A x=(nbr A x∩C)∪(nbr A x∩L):=by
      ext y
      have hy:y∈C∪L:=by rw [hpart]; simp
      simp only [mem_union,mem_inter] at *; tauto
    have hdis:Disjoint (nbr A x∩C) (nbr A x∩L):=by
      apply Finset.disjoint_left.mpr
      intro y hy hz
      exact Finset.disjoint_left.mp hCL (mem_inter.mp hy).2 (mem_inter.mp hz).2
    have hh:=congrArg Finset.card he
    rw [nbr_card,card_union_of_disjoint hdis] at hh
    exact hh
  have hsumL:∑ x∈L,GraphClassRows.d A x=L.card:=by
    rw [sum_congr rfl hLdeg]
    simp
  have hsum:=degreeSumEdges A hs hl
  rw [←hpart,sum_union hCL,sum_congr rfl hdegreeLocal,sum_add_distrib,hsumL,hcross] at hsum
  have hsumC: (∑ x∈C,(nbr A x∩C).card)=(∑ x∈C,h x)+2*C.card:=by
    have hEq:∀ x∈C,(nbr A x∩C).card=h x+2:=by
      intro x hx
      have hh:=hMin x hx
      change 2≤(nbr A x∩C).card at hh
      dsimp [h]
      omega
    rw [sum_congr rfl hEq,sum_add_distrib,sum_const,nsmul_eq_mul]
    change (∑ x∈C,h x)+C.card*2=(∑ x∈C,h x)+2*C.card
    rw [mul_comm C.card 2]
  rw [hsumC] at hsum
  change n≤(edgeSet A).card ∧ 2*((edgeSet A).card-n)=∑ x∈C,h x
  omega
#print axioms core_degree_excess
end ShapeReduction
