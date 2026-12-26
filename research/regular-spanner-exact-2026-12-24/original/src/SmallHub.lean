import LargeUGeometry
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem small_coloured_hub_excess (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U L:Finset (Fin n)) (h:Fin n→ℕ) (v s:Fin n) {k r j T a ex t:ℕ}
    (hUW:U⊆W) (hU:U.card=k+1+r) (hr:1≤r) (ht:2≤t) (hj:j≤3)
    (hT:T=∑ x∈W,h x)
    (hvW:v∈W) (hvU:v∉U) (hsU:s∉U)
    (hsym:∀ x y,A x y=A y x) (hvs:A v s=true)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hQdeg:(univ.filter (Q v)).card=k)
    (hLQ:∀ x∈L,Q v x) (hLnon:∀ x∈L,A v x=false)
    (hLa:L.card+a=k) (ha:2≤a)
    (hvdeg:GraphClassRows.d A v=h v+2) (hvj:h v+2+j=k)
    (hzero:∀ x∈U,h x=0→v∈nbr A x∩W)
    (hex:T+(a-2)≤2*ex) :
    k≤t+ex := by
  have hdis:Disjoint (nbr A v) L:=by
    apply Finset.disjoint_left.mpr
    intro x hx hxL
    have hA:A v x=true:=(mem_filter.mp hx).2
    rw [hLnon x hxL] at hA; contradiction
  have hsub:nbr A v∪L⊆univ.filter (Q v):=by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact mem_filter.mpr ⟨mem_univ _,hAQ v x (mem_filter.mp hx).2⟩
    · exact mem_filter.mpr ⟨mem_univ _,hLQ x hx⟩
  have hc:=card_le_card hsub
  rw [card_union_of_disjoint hdis,nbr_card,hvdeg,hQdeg] at hc
  have hAj:k-j≤a:=by omega
  let R:=U\nbr A v
  have hNv:s∈nbr A v:=mem_filter.mpr ⟨mem_univ _,hvs⟩
  have hNsub:nbr A v∩U⊆(nbr A v).erase s:=by
    intro x hx
    exact mem_erase.mpr ⟨fun he=>hsU (he ▸ (mem_inter.mp hx).2),(mem_inter.mp hx).1⟩
  have hh:=card_le_card hNsub
  rw [card_erase_of_mem hNv,nbr_card,hvdeg] at hh
  have hpart:=card_sdiff_add_card_inter U (nbr A v)
  rw [inter_comm] at hpart
  change R.card+(nbr A v∩U).card=U.card at hpart
  rw [hU] at hpart
  have hR:r+j+2≤R.card:=by omega
  have hRpos:∀ x∈R,1≤h x:=by
    intro x hx
    by_contra! he
    have h0:h x=0:=by omega
    have hm:=hzero x (mem_sdiff.mp hx).1 h0
    have hA:A x v=true:=(mem_filter.mp (mem_inter.mp hm).1).2
    have hvA:A v x=true:=by rwa [hsym]
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,hvA⟩)
  have hRs:=sum_le_sum hRpos
  rw [sum_const,nsmul_eq_mul,mul_one] at hRs
  change R.card≤∑ x∈R,h x at hRs
  have hvR:v∉R:=fun hvR=>hvU (mem_sdiff.mp hvR).1
  have hsubR:insert v R⊆W:=by
    intro x hx
    rcases mem_insert.mp hx with he|hx
    · exact he ▸ hvW
    · exact hUW (mem_sdiff.mp hx).1
  have hsum:=sum_le_sum_of_subset_of_nonneg hsubR (f:=h) (fun _ _ _=>Nat.zero_le _)
  rw [sum_insert hvR,←hT] at hsum
  omega
#print axioms small_coloured_hub_excess
theorem small_U_hub_waste (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U R:Finset (Fin n)) (h:Fin n→ℕ) (v x:Fin n) {k j T:ℕ}
    (hUW:U⊆W) (hRU:R⊆U) (hvW:v∈W) (hvR:v∉R) (hxR:x∈R)
    (hxne:x≠v) (hQxv:¬Q x v)
    (hQloop:¬Q x x) (hQdeg:(univ.filter (Q x)).card=k)
    (hQW:∀ y,Q x y→y∈W) (hQnear:∀ y,Q x y→stripNear A W x y)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hdeg:∀ y∈W,(nbr A y∩W).card≤h y+1+indicator (y∈U))
    (hxdeg:(nbr A x∩W).card=h x+2)
    (hAdj:∀ y∈nbr A x∩W,y∈U→y∉R→A y v=true)
    (hRpos:∀ y∈R,1≤h y) (hT:T=∑ y∈W,h y)
    (hvj:h v+2+j=k) :
    let P:=nbr A x∩W∩R
    T+2*P.card+5+j≥2*k+R.card+(∑ y∈P,(nbr A y∩P).card) := by
  let N:=nbr A x∩W
  let P:=N∩R
  let F:=fun y:Fin n=>(nbr A y∩W)\insert x (insert v N)
  have hxN:x∉N:=by simp [N,nbr,hl]
  have hvN:v∉N:=by
    intro hvN
    exact hQxv (hAQ x v (mem_filter.mp (mem_inter.mp hvN).1).2)
  have hxW:=hUW (hRU hxR)
  have hCover:univ.filter (Q x)⊆N∪N.biUnion F:=by
    intro y hy
    have hq:Q x y:=(mem_filter.mp hy).2
    have hyW:=hQW y hq
    have hyne:y≠x:=fun he=>hQloop (he ▸ hq)
    have hyv:y≠v:=fun he=>hQxv (he ▸ hq)
    rcases hQnear y hq with he|he|⟨z,hzW,hxz,hzy⟩
    · exact (hyne he.symm).elim
    · exact mem_union_left _ (by simp [N,nbr,he,hyW])
    · by_cases hyN:y∈N
      · exact mem_union_left _ hyN
      · have hzN:z∈N:=by simp [N,nbr,hxz,hzW]
        exact mem_union_right _ (mem_biUnion.mpr ⟨z,hzN,mem_sdiff.mpr ⟨by simp [nbr,hzy,hyW],by simp [hyne,hyv,hyN]⟩⟩)
  have hc:=card_le_card hCover
  rw [hQdeg] at hc
  have hcu:=card_union_le (s:=N) (t:=N.biUnion F)
  have hB:=card_biUnion_le (s:=N) (t:=F)
  have hlocal:∀ y∈N,(F y).card+(if y∈P then (nbr A y∩P).card else 0)≤h y+indicator (y∈P):=by
    intro y hy
    have hyW: y∈W:=(mem_inter.mp hy).2
    have hAx:A x y=true:=(mem_filter.mp (mem_inter.mp hy).1).2
    have hxNy:x∈nbr A y∩W:=by simp [nbr,hs y x,hAx,hxW]
    have hdegY:=hdeg y hyW
    by_cases hyP:y∈P
    · have hyU:=hRU (mem_inter.mp hyP).2
      have hsub:insert x (nbr A y∩P)⊆nbr A y∩W:=by
        intro z hz
        rcases mem_insert.mp hz with he|hz
        · exact he ▸ hxNy
        · exact mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp (mem_inter.mp hz).2).1).2⟩
      have hdis:Disjoint (F y) (insert x (nbr A y∩P)):=by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        apply (mem_sdiff.mp hz).2
        rcases mem_insert.mp hz' with rfl|hz'
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp (mem_inter.mp hz').2).1)
      have hsub':F y∪insert x (nbr A y∩P)⊆nbr A y∩W:=union_subset sdiff_subset hsub
      have hc:=card_le_card hsub'
      rw [card_union_of_disjoint hdis,card_insert_of_notMem (fun hh=>hxN (mem_inter.mp (mem_inter.mp hh).2).1)] at hc
      simp [indicator,hyU] at hdegY
      change (F y).card+((nbr A y∩P).card+1)≤(nbr A y∩W).card at hc
      simp [hyP,indicator]
      omega
    · have hyR:y∉R:=fun h=>hyP (mem_inter.mpr ⟨hy,h⟩)
      by_cases hyU:y∈U
      · have hvNy:v∈nbr A y∩W:=by simp [nbr,hAdj y hy hyU hyR,hvW]
        have hsub:insert x (insert v (F y))⊆nbr A y∩W:=by
          intro z hz
          rcases mem_insert.mp hz with he|hz
          · exact he ▸ hxNy
          · rcases mem_insert.mp hz with he|hz
            · exact he ▸ hvNy
            · exact (mem_sdiff.mp hz).1
        have hxF:x∉F y:=fun h=>(mem_sdiff.mp h).2 (mem_insert_self _ _)
        have hvF:v∉F y:=fun h=>(mem_sdiff.mp h).2 (mem_insert_of_mem (mem_insert_self _ _))
        have hc:=card_le_card hsub
        rw [card_insert_of_notMem (by simp [hxne,hxF]),card_insert_of_notMem hvF] at hc
        simp [indicator,hyU] at hdegY
        simp [hyP,indicator]
        omega
      · have hsub:insert x (F y)⊆nbr A y∩W:=by
          intro z hz
          rcases mem_insert.mp hz with he|hz
          · exact he ▸ hxNy
          · exact (mem_sdiff.mp hz).1
        have hxF:x∉F y:=fun h=>(mem_sdiff.mp h).2 (mem_insert_self _ _)
        have hc:=card_le_card hsub
        rw [card_insert_of_notMem hxF] at hc
        simp [indicator,hyU] at hdegY
        simp [hyP,indicator]
        omega
  have hsum:=sum_le_sum hlocal
  rw [sum_add_distrib,sum_add_distrib,←sum_filter] at hsum
  have hPN:N.filter (fun y=>y∈P)=P:=by
    ext y
    simp only [mem_filter]
    exact ⟨fun h=>h.2,fun h=>⟨(mem_inter.mp h).1,h⟩⟩
  rw [hPN] at hsum
  have hI:(∑ y∈N,indicator (y∈P))=P.card:=by
    calc
      _=(N.filter (fun y=>y∈P)).card:=by rw [card_filter]; rfl
      _=_:=by rw [hPN]
  rw [hI] at hsum
  change N.card=h x+2 at hxdeg
  have hW: k+(∑ y∈P,(nbr A y∩P).card)≤h x+2+(∑ y∈N,h y)+P.card:=by omega
  let R':=R\insert x N
  have hRsub:R'⊆W:=subset_trans sdiff_subset (subset_trans hRU hUW)
  have hdis:Disjoint (insert v (insert x N)) R':=by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    rcases mem_insert.mp hy with he|hy
    · exact hvR (he ▸ (mem_sdiff.mp hy').1)
    · exact (mem_sdiff.mp hy').2 hy
  have hWsub:insert v (insert x N)∪R'⊆W:=by
    apply union_subset _ hRsub
    intro y hy
    rcases mem_insert.mp hy with he|hy
    · exact he ▸ hvW
    · rcases mem_insert.mp hy with he|hy
      · exact he ▸ hxW
      · exact (mem_inter.mp hy).2
  have hTs:=sum_le_sum_of_subset_of_nonneg hWsub (f:=h) (fun _ _ _=>Nat.zero_le _)
  rw [sum_union hdis,sum_insert (by simp [hxne.symm,hvN]),sum_insert hxN,←hT] at hTs
  have hRlower:=sum_le_sum (fun y (hy:y∈R')=>hRpos y (mem_sdiff.mp hy).1)
  rw [sum_const,nsmul_eq_mul,mul_one] at hRlower
  change R'.card≤∑ y∈R',h y at hRlower
  have hRpartition:=card_sdiff_add_card_inter R (insert x N)
  have heq:R∩insert x N=insert x P:=by
    ext y
    simp only [mem_inter,mem_insert,P]
    constructor
    · rintro ⟨hy,he|hyN⟩
      · exact Or.inl he
      · exact Or.inr ⟨hyN,hy⟩
    · rintro (rfl|⟨hyN,hyR⟩)
      · exact ⟨hxR,Or.inl rfl⟩
      · exact ⟨hyR,Or.inr hyN⟩
  rw [heq,card_insert_of_notMem (fun hh=>hxN (mem_inter.mp hh).1)] at hRpartition
  change R'.card+(P.card+1)=R.card at hRpartition
  change T+2*P.card+5+j≥2*k+R.card+(∑ y∈P,(nbr A y∩P).card)
  omega
#print axioms small_U_hub_waste
end ShapeReduction
