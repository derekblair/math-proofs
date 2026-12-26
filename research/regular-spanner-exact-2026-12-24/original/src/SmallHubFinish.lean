import SmallHub
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem adjacent_R_overlap (A:Fin n→Fin n→Bool) (R:Finset (Fin n)) (x y:Fin n)
    (_hx:x∈R) (hy:y∈R) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false) (hxy:A x y=true) :
    let P:=nbr A x∩R
    let B:=nbr A y∩R
    let C:=P∩B
    2*C.card≤∑ z∈P,(nbr A z∩P).card := by
  let P:=nbr A x∩R
  let B:=nbr A y∩R
  let C:=P∩B
  have hyP:y∈P:=by simp [P,nbr,hxy,hy]
  have hyB:y∉B:=by simp [B,nbr,hl]
  have hyC:y∉C:=fun he=>hyB (mem_inter.mp he).2
  have hsub:insert y C⊆P:=by
    intro z hz
    rcases mem_insert.mp hz with he|hz
    · exact he ▸ hyP
    · exact (mem_inter.mp hz).1
  have hsum:=sum_le_sum_of_subset_of_nonneg hsub (f:=fun z=>(nbr A z∩P).card) (fun _ _ _=>Nat.zero_le _)
  rw [sum_insert hyC] at hsum
  have hycnt:(nbr A y∩P).card≥C.card:=by
    apply card_le_card
    intro z hz
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).2).1,(mem_inter.mp hz).1⟩
  have hClow:∀ z∈C,1≤(nbr A z∩P).card:=by
    intro z hz
    have hA:A y z=true:=(mem_filter.mp (mem_inter.mp (mem_inter.mp hz).2).1).2
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rwa [hs]⟩,hyP⟩⟩
  have hc:=sum_le_sum hClow
  rw [sum_const,nsmul_eq_mul,mul_one] at hc
  change C.card≤∑ z∈C,(nbr A z∩P).card at hc
  change 2*C.card≤∑ z∈P,(nbr A z∩P).card
  omega
#print axioms adjacent_R_overlap

theorem R0_waste_finish (A:Fin n→Fin n→Bool) (R R0:Finset (Fin n))
    {k j r ζ T ex:ℕ} (hj:j≤3) (hr:1≤r)
    (hR:R.card=r+j+ζ) (hR0:r+ζ≤R0.card) (hsub:R0⊆R)
    (h2ex:T≤2*ex)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hbound:∀ x∈R0,let P:=nbr A x∩R
      T+2*P.card+5+j≥2*k+R.card+∑ y∈P,(nbr A y∩P).card) :
    2*k-8≤2*ex ∨ (r=1∧2*k-10≤2*ex) := by
  by_cases hAdj:∃ x∈R0,∃ y∈R0,A x y=true
  · obtain ⟨x,hx,y,hy,hA⟩:=hAdj
    let P:=nbr A x∩R
    let B:=nbr A y∩R
    let C:=P∩B
    have hsum:=card_union_add_card_inter P B
    have hsub':P∪B⊆R:=union_subset inter_subset_right inter_subset_right
    have hcard:=card_le_card hsub'
    have hO:=adjacent_R_overlap A R x y (hsub hx) (hsub hy) hs hl hA
    have hO':=adjacent_R_overlap A R y x (hsub hy) (hsub hx) hs hl (by rwa [hs])
    change 2*C.card≤∑ z∈P,(nbr A z∩P).card at hO
    change 2*(B∩P).card≤∑ z∈B,(nbr A z∩B).card at hO'
    rw [inter_comm B P] at hO'
    change 2*C.card≤∑ z∈B,(nbr A z∩B).card at hO'
    have hbx:=hbound x hx; have hby:=hbound y hy
    change T+2*P.card+5+j≥2*k+R.card+∑ z∈P,(nbr A z∩P).card at hbx
    change T+2*B.card+5+j≥2*k+R.card+∑ z∈B,(nbr A z∩B).card at hby
    change (P∪B).card+C.card=P.card+B.card at hsum
    left; omega
  · have hR0ne:R0.Nonempty:=card_pos.mp (by omega)
    obtain ⟨x,hx⟩:=hR0ne
    let P:=nbr A x∩R
    have hP:P⊆R\R0:=by
      intro y hy
      exact mem_sdiff.mpr ⟨(mem_inter.mp hy).2,fun hyR=>hAdj ⟨x,hx,y,hyR,(mem_filter.mp (mem_inter.mp hy).1).2⟩⟩
    have hp:=card_le_card hP
    rw [card_sdiff_of_subset hsub,hR] at hp
    have hb:=hbound x hx
    change T+2*P.card+5+j≥2*k+R.card+∑ y∈P,(nbr A y∩P).card at hb
    by_cases he:r=1
    · exact Or.inr ⟨he,by omega⟩
    · left; omega
#print axioms R0_waste_finish
theorem small_U_hub_finish (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (h:Fin n→ℕ) (v:Fin n) {k r j T ex:ℕ}
    (hUW:U⊆W) (hU:U.card=k+1+r) (hr:1≤r) (hj:j≤3) (hvU:v∈U)
    (hT:T=∑ x∈W,h x) (h2ex:T≤2*ex)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hQsym:∀ x y,Q x y↔Q y x)
    (hQloop:∀ x,¬Q x x) (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQW:∀ x∈U,∀ y,Q x y→y∈W)
    (hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ y∈W,(nbr A y∩W).card≤h y+1+indicator (y∈U))
    (hUdeg:∀ x∈U,(nbr A x∩W).card=h x+2)
    (hvj:h v+2+j=k)
    (hzero:∀ x∈U,h x=0→v∈nbr A x∩W) :
    2*k-8≤2*ex ∨ (r=1∧2*k-10≤2*ex) := by
  let N:=nbr A v∩W
  let R:=U\insert v N
  let R0:=R.filter (fun x=>¬Q v x)
  let ζ:=(N\U).card
  have hvW:=hUW hvU
  have hvN:v∉N:=by simp [N,nbr,hl]
  have hNW:nbr A v⊆W:=fun x hx=>hQW v hvU x (hAQ v x (mem_filter.mp hx).2)
  have hNcard:N.card=h v+2:=hUdeg v hvU
  have hRsub:R⊆U:=sdiff_subset
  have hRv:v∉R:=by simp [R]
  have hRsize:R.card=r+j+ζ:=by
    have hnu:=card_sdiff_add_card_inter N U
    change ζ+(N∩U).card=N.card at hnu
    have hRU:=card_sdiff_add_card_inter U (insert v N)
    have he:U∩insert v N=insert v (N∩U):=by
      ext x
      simp only [mem_inter,mem_insert]
      constructor
      · rintro ⟨hx,he|hn⟩
        · exact Or.inl he
        · exact Or.inr ⟨hn,hx⟩
      · rintro (rfl|⟨hn,hu⟩)
        · exact ⟨hvU,Or.inl rfl⟩
        · exact ⟨hu,Or.inr hn⟩
    rw [he,card_insert_of_notMem (fun hh=>hvN (mem_inter.mp hh).1)] at hRU
    change R.card+((N∩U).card+1)=U.card at hRU
    rw [hU] at hRU
    omega
  have hRpos:∀ x∈R,1≤h x:=by
    intro x hx
    by_contra! hh
    have h0:h x=0:=by omega
    have hvA:A x v=true:=(mem_filter.mp (mem_inter.mp (hzero x (hRsub hx) h0)).1).2
    have hxN:x∈N:=mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rwa [hs]⟩,hUW (hRsub hx)⟩
    exact (mem_sdiff.mp hx).2 (mem_insert_of_mem hxN)
  have hR0size:r+ζ≤R0.card:=by
    let B:=R.filter (Q v)
    have hdis:Disjoint N B:=by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_insert_of_mem hx)
    have hqsub:N∪B⊆univ.filter (Q v):=by
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact mem_filter.mpr ⟨mem_univ _,hAQ v x (mem_filter.mp (mem_inter.mp hx).1).2⟩
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    have hc:=card_le_card hqsub
    rw [card_union_of_disjoint hdis,hNcard,hQdeg] at hc
    have he:R0∪B=R:=by ext x; simp [R0,B]; tauto
    have hd:Disjoint R0 B:=by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have hcard:=congrArg Finset.card he
    rw [card_union_of_disjoint hd,hRsize] at hcard
    omega
  apply R0_waste_finish A R R0 hj hr hRsize hR0size (filter_subset _ _) h2ex hs hl
  intro x hx
  have hxR:x∈R:=(mem_filter.mp hx).1
  have hxU:=hRsub hxR
  have hQxv:¬Q x v:=fun hq=>(mem_filter.mp hx).2 ((hQsym x v).mp hq)
  have hxne:x≠v:=fun he=>hRv (he ▸ hxR)
  have hAdj:∀ y∈nbr A x∩W,y∈U→y∉R→A y v=true:=by
    intro y hy hyU hyR
    have hyin:y∈insert v N:=by
      by_contra h
      exact hyR (mem_sdiff.mpr ⟨hyU,h⟩)
    rcases mem_insert.mp hyin with he|he
    · subst y
      have hA:A x v=true:=(mem_filter.mp (mem_inter.mp hy).1).2
      exact (hQxv (hAQ x v hA)).elim
    · rw [hs]; exact (mem_filter.mp (mem_inter.mp he).1).2
  have hw:=small_U_hub_waste A Q W U R h v x hUW hRsub hvW hRv hxR hxne hQxv (hQloop x) (hQdeg x) (hQW x hxU) (hQnear x hxU) hs hl hAQ hdeg (hUdeg x hxU) hAdj hRpos hT hvj
  have he:nbr A x∩W∩R=nbr A x∩R:=by
    ext y; simp only [mem_inter]
    constructor
    · tauto
    · intro ⟨hy,hR⟩; exact ⟨⟨hy,hUW (hRsub hR)⟩,hR⟩
  dsimp only at hw
  dsimp only
  rwa [he] at hw
#print axioms small_U_hub_finish
end ShapeReduction
