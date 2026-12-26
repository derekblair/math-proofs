import K5Topo
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem degree_two_tight_reaches_all
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) (W:Finset (Fin n))
    (u z w y:Fin n) {k:ℕ}
    (hu:u∈W) (hs:∀ x y,A x y=A y x)
    (hN:nbr A u∩W={z,w})
    (hQloop:¬Q u u) (hQdeg:(univ.filter (Q u)).card=k)
    (hQW:∀ x,Q u x→x∈W) (hQnear:∀ x,Q u x→stripNear A W u x)
    (hdeg:(nbr A z∩W).card+(nbr A w∩W).card=k)
    (hy:y∈nbr A w∩W) (hyne:y≠u) : Q u y := by
  let Z:=nbr A z∩W
  let B:=nbr A w∩W
  let C:=insert z (insert w ((Z∪B).erase u))
  have hzN:z∈nbr A u∩W:=by rw [hN]; simp
  have hwN:w∈nbr A u∩W:=by rw [hN]; simp
  have huZ:u∈Z:=by simp [Z,nbr,hs z u,(mem_filter.mp (mem_inter.mp hzN).1).2,hu]
  have huB:u∈B:=by simp [B,nbr,hs w u,(mem_filter.mp (mem_inter.mp hwN).1).2,hu]
  have huZB:u∈Z∪B:=mem_union_left _ huZ
  have hsub:univ.filter (Q u)⊆C:=by
    intro t ht
    have hq:Q u t:=(mem_filter.mp ht).2
    have htW:=hQW t hq
    have htne:t≠u:=fun he=>hQloop (he ▸ hq)
    rcases hQnear t hq with he|he|⟨v,hvW,huv,hvt⟩
    · exact (htne he.symm).elim
    · have htN:t∈nbr A u∩W:=by simp [nbr,he,htW]
      rw [hN] at htN
      rcases mem_insert.mp htN with he|he
      · simp [C,he]
      · simp [C,mem_singleton.mp he]
    · have hvN:v∈nbr A u∩W:=by simp [nbr,huv,hvW]
      rw [hN] at hvN
      have htm:t∈Z∪B:=by
        rcases mem_insert.mp hvN with he|he
        · subst v; exact mem_union_left _ (by simp [Z,nbr,hvt,htW])
        · have h':v=w:=mem_singleton.mp he
          subst v; exact mem_union_right _ (by simp [B,nbr,hvt,htW])
      exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨htne,htm⟩))
  have h1:=card_insert_le (s:=insert w ((Z∪B).erase u)) (a:=z)
  have h2:=card_insert_le (s:=(Z∪B).erase u) (a:=w)
  rw [card_erase_of_mem huZB] at h2
  have hsum:=card_union_add_card_inter Z B
  have hc:1≤(Z∩B).card:=card_pos.mpr ⟨u,mem_inter.mpr ⟨huZ,huB⟩⟩
  have hp:1≤(Z∪B).card:=card_pos.mpr ⟨u,huZB⟩
  change Z.card+B.card=k at hdeg
  have hC:C.card≤k:=by dsimp [C]; omega
  have he:univ.filter (Q u)=C:=eq_of_subset_of_card_le hsub (by rw [hQdeg]; exact hC)
  have hyC:y∈C:=mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hyne,mem_union_right _ hy⟩))
  rw [←he] at hyC
  exact (mem_filter.mp hyC).2
#print axioms degree_two_tight_reaches_all
theorem k5_port_count_finish
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (h:Fin n→ℕ) (a b:Fin n)
    (hUW:U⊆W) (ha:a∈U) (hb:b∈U) (hab:a≠b) (habA:A a b=false)
    (ha1:h a=1) (hb1:h b=1) (hrest:∀ x∈W,x≠a→x≠b→h x=0)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQloop:∀ x,¬Q x x) (hQdeg:∀ x,(univ.filter (Q x)).card=5)
    (hQW:∀ x∈U,∀ y,Q x y→y∈W) (hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ y∈W,(nbr A y∩W).card=h y+1+indicator (y∈U))
    (hpairNo:∀ x∈U\({a,b}:Finset (Fin n)),∀ y∈nbr A x∩W,∀ z∈nbr A x∩W,y≠z→A y z=false)
    (hEven:U.card%2=0) :
    U.card=6 := by
  let U0:=U\({a,b}:Finset (Fin n))
  let X:=U0.filter (fun x=>A a x=true∧A b x=false)
  let Y:=U0.filter (fun x=>A b x=true∧A a x=false)
  let C:=U0.filter (fun x=>A a x=true∧A b x=true)
  let N:=nbr A a∩W
  have hzero:=k5_zero_neighbours A Q W U h a b hUW ha hb ha1 hb1 hrest hs hl hQloop hQdeg hQW hQnear hdeg
  have hX:=k5_single_hub_other A W U a b hUW ha hb hab hs hl hzero hpairNo
  have hYcard:X.card=Y.card:=k5_port_bijection A W U a b ha hb hab hUW hs hl hzero hpairNo
  have hzero':∀ x∈U\({b,a}:Finset (Fin n)),(nbr A x∩W).card=2∧nbr A x∩W⊆U∧(b∈nbr A x∩W∨a∈nbr A x∩W):=by
    intro x hx; rw [pair_comm] at hx
    have hh:=hzero x hx
    exact ⟨hh.1,hh.2.1,hh.2.2.symm⟩
  have hpairNo':∀ x∈U\({b,a}:Finset (Fin n)),∀ y∈nbr A x∩W,∀ z∈nbr A x∩W,y≠z→A y z=false:=by
    intro x hx; rw [pair_comm] at hx; exact hpairNo x hx
  have hY:∀ y∈Y,∃ x∈X,nbr A y∩W={b,x}:=by
    have hh:=k5_single_hub_other A W U b a hUW hb ha hab.symm hs hl hzero' hpairNo'
    dsimp only at hh
    rw [pair_comm b a] at hh
    exact hh
  have haN:a∉N:=by simp [N,nbr,hl]
  have hbN:b∉N:=by simp [N,nbr,habA]
  have hNcard:N.card=3:=by dsimp [N]; rw [hdeg a (hUW ha),ha1]; simp [indicator,ha]
  have hCpair:∀ x∈C,nbr A x∩W={a,b}:=by
    intro x hx
    have hxa:A x a=true:=by rw [hs]; exact (mem_filter.mp hx).2.1
    have hxb:A x b=true:=by rw [hs]; exact (mem_filter.mp hx).2.2
    have hsub:({a,b}:Finset (Fin n))⊆nbr A x∩W:=by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with he|he
      · subst v; simp [nbr,hxa,hUW ha]
      · subst v; simp [nbr,hxb,hUW hb]
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair hab,(hzero x (mem_filter.mp hx).1).1])).symm
  have hXY:Disjoint X Y:=by
    apply Finset.disjoint_left.mpr; intro x hx hy
    have hh: A a x=true:=(mem_filter.mp hx).2.1
    rw [(mem_filter.mp hy).2.2] at hh; contradiction
  have hXYC:Disjoint (X∪Y) C:=by
    apply Finset.disjoint_left.mpr; intro x hx hc
    rcases mem_union.mp hx with hx|hx
    · have hh:A b x=true:=(mem_filter.mp hc).2.2
      rw [(mem_filter.mp hx).2.2] at hh; contradiction
    · have hh:A a x=true:=(mem_filter.mp hc).2.1
      rw [(mem_filter.mp hx).2.2] at hh; contradiction
  have hpart:(X∪Y)∪C=U0:=by
    ext x
    simp only [X,Y,C,mem_union,mem_filter]
    constructor
    · tauto
    · intro hx
      have hh: A a x=true∨A b x=true:=by
        rcases (hzero x hx).2.2 with he|he
        · exact Or.inl (by rw [hs]; exact (mem_filter.mp (mem_inter.mp he).1).2)
        · exact Or.inr (by rw [hs]; exact (mem_filter.mp (mem_inter.mp he).1).2)
      cases ha':A a x <;> cases hb':A b x <;> simp_all
  have hcard0:=congrArg Finset.card hpart
  rw [card_union_of_disjoint hXYC,card_union_of_disjoint hXY,←hYcard] at hcard0
  have hU0c:=card_sdiff_add_card_eq_card (show ({a,b}:Finset (Fin n))⊆U by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption)
  rw [card_pair hab] at hU0c
  change U0.card+2=U.card at hU0c
  have hCdis:Disjoint X C:=by
    apply Finset.disjoint_left.mpr; intro x hx hc
    exact Finset.disjoint_left.mp hXYC (mem_union_left _ hx) hc
  have hsubXC:X∪C⊆N:=by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩,hUW (mem_sdiff.mp (mem_filter.mp hx).1).1⟩
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩,hUW (mem_sdiff.mp (mem_filter.mp hx).1).1⟩
  have hport:=card_le_card hsubXC
  rw [card_union_of_disjoint hCdis,hNcard] at hport
  let B:=if C.Nonempty then insert b Y else Y
  have hreach:univ.filter (Q a)⊆N∪B:=by
    intro z hz
    have hq:Q a z:=(mem_filter.mp hz).2
    have hzW:=hQW a ha z hq
    have hzne:z≠a:=fun he=>hQloop a (he ▸ hq)
    rcases hQnear a ha z hq with he|he|⟨v,hvW,hav,hvz⟩
    · exact (hzne he.symm).elim
    · exact mem_union_left _ (by simp [N,nbr,he,hzW])
    · have hvN:v∈N:=by simp [N,nbr,hav,hvW]
      have hvne:v≠a:=fun he=>haN (he ▸ hvN)
      have hvnb:v≠b:=fun he=>hbN (he ▸ hvN)
      by_cases hvU:v∈U
      · have hv0:v∈U0:=mem_sdiff.mpr ⟨hvU,by simp [hvne,hvnb]⟩
        by_cases hbA:A b v=true
        · have hvC:v∈C:=mem_filter.mpr ⟨hv0,hav,hbA⟩
          have hh:z∈nbr A v∩W:=by simp [nbr,hvz,hzW]
          rw [hCpair v hvC,mem_insert,mem_singleton] at hh
          have he:z=b:=hh.resolve_left hzne
          exact mem_union_right _ (by simp [B,show C.Nonempty from ⟨v,hvC⟩,he])
        · have hbAf:A b v=false:=by cases he:A b v <;> simp_all
          have hvX:v∈X:=mem_filter.mpr ⟨hv0,hav,hbAf⟩
          obtain ⟨y,hy,hvy⟩:=hX v hvX
          have hh:z∈nbr A v∩W:=by simp [nbr,hvz,hzW]
          rw [hvy,mem_insert,mem_singleton] at hh
          have he:z=y:=hh.resolve_left hzne
          have hyY:y∈Y:=hy
          exact mem_union_right _ (by
            rw [he]
            by_cases hc:C.Nonempty
            · simp only [B,hc,ite_true]; exact mem_insert_of_mem hyY
            · simp only [B,hc,ite_false]; exact hyY)
      · have hvdeg:(nbr A v∩W).card=1:=by rw [hdeg v hvW,hrest v hvW hvne hvnb]; simp [indicator,hvU]
        have haV:a∈nbr A v∩W:=by simp [nbr,hs v a,hav,hUW ha]
        have he:nbr A v∩W={a}:=(eq_of_subset_of_card_le (singleton_subset_iff.mpr haV) (by rw [card_singleton,hvdeg])).symm
        have hh:z∈nbr A v∩W:=by simp [nbr,hvz,hzW]
        rw [he,mem_singleton] at hh
        exact (hzne hh).elim
  have hQcard:=card_le_card hreach
  rw [hQdeg] at hQcard
  have hUN:=card_union_le (s:=N) (t:=B)
  have hBcard:B.card≤Y.card+indicator C.Nonempty:=by
    by_cases hh:C.Nonempty
    · simp only [B,hh,ite_true,indicator]
      exact card_insert_le b Y
    · simp [B,hh,indicator]
  have hreachC:2≤X.card+indicator C.Nonempty:=by rw [hNcard] at hUN; omega
  have hnot3:¬(C.card=0∧X.card=3):=by
    rintro ⟨hc,hx3⟩
    have hXC:X⊆N:=subset_trans subset_union_left hsubXC
    have hNQ:X⊆univ.filter (Q a):=fun y hy=>mem_filter.mpr ⟨mem_univ _,hAQ a y (mem_filter.mp (mem_inter.mp (hXC hy)).1).2⟩
    have hYQ:Y⊆univ.filter (Q a):=by
      intro y hy
      obtain ⟨x,hx,hNy⟩:=hY y hy
      have hy0:y∈U0:=(mem_filter.mp hy).1
      have hx0:x∈U0:=(mem_filter.mp hx).1
      have hxW: x∈W:=hUW (mem_sdiff.mp hx0).1
      have hyU:y∈U:=(mem_sdiff.mp hy0).1
      have hay:a∈nbr A x∩W:=by simp [nbr,hs x a,(mem_filter.mp hx).2.1,hUW ha]
      have hayne:a≠y:=fun he=>(mem_sdiff.mp hy0).2 (he.symm ▸ mem_insert_self a {b})
      have hdegB:(nbr A b∩W).card=3:=by rw [hdeg b (hUW hb),hb1]; simp [indicator,hb]
      have hdegX: (nbr A x∩W).card=2:=(hzero x hx0).1
      have hq:=degree_two_tight_reaches_all A Q W y b x a (hUW hyU) hs hNy (hQloop y) (hQdeg y) (hQW y hyU) (hQnear y hyU) (by rw [hdegB,hdegX]) hay hayne
      exact mem_filter.mpr ⟨mem_univ _,(hQsym y a).mp hq⟩
    have hc:=card_le_card (union_subset hNQ hYQ)
    rw [card_union_of_disjoint hXY,hQdeg,←hYcard,hx3] at hc
    omega
  have hCpar:C.card%2=0:=by omega
  have hCind:indicator C.Nonempty≤1:=by by_cases h:C.Nonempty <;> simp [indicator,h]
  by_cases hc:C.card=0
  · have hCn:¬C.Nonempty:=fun he=>by have hh:=card_pos.mpr he; omega
    simp [indicator,hCn] at hreachC
    have hx2:X.card=2:=by
      by_contra! hh
      have he:X.card=3:=by omega
      exact hnot3 ⟨hc,he⟩
    omega
  · have hC2:C.card=2:=by omega
    have hx1:X.card=1:=by omega
    omega
#print axioms k5_port_count_finish
end ShapeReduction
