import DegreeTwoCol
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem two_neighbour_union_bound (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W:Finset (Fin n)) (u z w:Fin n) {k:ℕ}
    (huW:u∈W) (hs:∀ x y,A x y=A y x)
    (hN:nbr A u∩W={z,w})
    (hQloop:¬Q u u) (hQdeg:(univ.filter (Q u)).card=k)
    (hQW:∀ x,Q u x→x∈W) (hQnear:∀ x,Q u x→stripNear A W u x) :
    let Z:=nbr A z∩W
    let B:=nbr A w∩W
    k+(Z∩B).card≤Z.card+B.card+1 := by
  let Z:=nbr A z∩W
  let B:=nbr A w∩W
  have hzN:z∈nbr A u∩W:=by rw [hN]; simp
  have hwN:w∈nbr A u∩W:=by rw [hN]; simp
  have huZ:u∈Z:=by simp [Z,nbr,hs z u,(mem_filter.mp (mem_inter.mp hzN).1).2,huW]
  have huB:u∈B:=by simp [B,nbr,hs w u,(mem_filter.mp (mem_inter.mp hwN).1).2,huW]
  have huZB:u∈Z∪B:=mem_union_left _ huZ
  have hsub:univ.filter (Q u)⊆insert z (insert w ((Z∪B).erase u)):=by
    intro y hy
    have hq:Q u y:=(mem_filter.mp hy).2
    have hyW:=hQW y hq
    have hyne:y≠u:=fun he=>hQloop (he ▸ hq)
    rcases hQnear y hq with he|he|⟨v,hvW,huv,hvy⟩
    · exact (hyne he.symm).elim
    · have hyN:y∈nbr A u∩W:=by simp [nbr,he,hyW]
      rw [hN] at hyN
      rcases mem_insert.mp hyN with he|he
      · simp [he]
      · simp [mem_singleton.mp he]
    · have hvN:v∈nbr A u∩W:=by simp [nbr,huv,hvW]
      rw [hN] at hvN
      have hymn:y∈Z∪B:=by
        rcases mem_insert.mp hvN with he|he
        · subst v; exact mem_union_left _ (by simp [Z,nbr,hvy,hyW])
        · have h':v=w:=mem_singleton.mp he
          subst v; exact mem_union_right _ (by simp [B,nbr,hvy,hyW])
      exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hyne,hymn⟩))
  have hc:=card_le_card hsub
  rw [hQdeg] at hc
  have h1:=card_insert_le (s:=insert w ((Z∪B).erase u)) (a:=z)
  have h2:=card_insert_le (s:=(Z∪B).erase u) (a:=w)
  rw [card_erase_of_mem huZB] at h2
  have hsum:=card_union_add_card_inter Z B
  have hpos:=card_pos.mpr ⟨u,huZB⟩
  change k+(Z∩B).card≤Z.card+B.card+1
  omega
#print axioms two_neighbour_union_bound
theorem k5_two_hubs (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (h:Fin n→ℕ) (u z w:Fin n)
    (hUW:U⊆W) (hu:u∈U) (hz:z∈U) (hw:w∈U) (h0:h u=0)
    (hne:z≠w) (hzw:A z w=false) (hN:nbr A u∩W={z,w})
    (horder:h z≤h w) (hbase:1≤h z+h w)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQloop:∀ x,¬Q x x) (hQdeg:∀ x,(univ.filter (Q x)).card=5)
    (hQW:∀ x∈U,∀ y,Q x y→y∈W) (hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ y∈W,(nbr A y∩W).card=h y+1+indicator (y∈U))
    (hT:(∑ y∈W,h y)≤2) :
    ∃ a∈U,∃ b∈U,a≠b∧A a b=false∧h a=1∧h b=1∧
      (∀ q∈W,q≠a→q≠b→h q=0) := by
  have hUdeg:∀ x∈U,(nbr A x∩W).card=h x+2:=by
    intro x hx
    rw [hdeg x (hUW hx)]; simp [indicator,hx]
  have hpair:∀ a b,a∈W→b∈W→a≠b→h a+h b≤2:=by
    intro a b ha hb hab
    have hsub:({a,b}:Finset (Fin n))⊆W:=by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
    have hh:=sum_le_sum_of_subset_of_nonneg hsub (f:=h) (fun _ _ _=>Nat.zero_le _)
    rw [sum_pair hab] at hh
    omega
  have hRest:∀ a b,a∈U→b∈U→a≠b→h a=1→h b=1→∀ q∈W,q≠a→q≠b→h q=0:=by
    intro a b ha hb hab ha1 hb1 q hq hqa hqb
    have hsub:({q,a,b}:Finset (Fin n))⊆W:=by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl|rfl; exact hq; exact hUW ha; exact hUW hb
    have hh:=sum_le_sum_of_subset_of_nonneg hsub (f:=h) (fun _ _ _=>Nat.zero_le _)
    rw [sum_insert (by simp [hqa,hqb]),sum_pair hab,ha1,hb1] at hh
    omega
  have hh:=hpair z w (hUW hz) (hUW hw) hne
  by_cases hZ:h z=0
  · have hdu:(nbr A u∩W).card=2:=by rw [hUdeg u hu,h0]
    have hdz:(nbr A z∩W).card=2:=by rw [hUdeg z hz,hZ]
    have hnz:z∈nbr A u∩W:=by rw [hN]; simp
    have hzu:A z u=true:=by rw [hs]; exact (mem_filter.mp (mem_inter.mp hnz).1).2
    have huNz:u∈nbr A z∩W:=by simp [nbr,hzu,hUW hu]
    have hcard:((nbr A z∩W).erase u).card=1:=by rw [card_erase_of_mem huNz,hdz]
    obtain ⟨t,ht⟩:=card_eq_one.mp hcard
    have htN:t∈(nbr A z∩W).erase u:=by rw [ht]; simp
    have htW:t∈W:=(mem_inter.mp (mem_erase.mp htN).2).2
    have htu:t≠u:=(mem_erase.mp htN).1
    have hzt:A z t=true:=(mem_filter.mp (mem_inter.mp (mem_erase.mp htN).2).1).2
    have htw:t≠w:=by intro he; rw [he,hzw] at hzt; contradiction
    have hztN:nbr A z∩W={u,t}:=by rw [←insert_erase huNz,ht]
    have hneed:=ShapeANoHub.W_neighbour_sum A Q W z (hUW hz) hs hl (hQloop z) (hQdeg z) (hQW z hz) (hQnear z hz)
    rw [hztN,sum_pair htu.symm,hdu] at hneed
    have hdt:=hdeg t htW
    have htpos:1≤h t:=by by_cases htU:t∈U <;> simp [indicator,htU] at hdt <;> omega
    have htwB:=hpair t w htW (hUW hw) htw
    have ht1:h t=1:=by omega
    have hw1:h w=1:=by omega
    have htU:t∈U:=by by_contra hh; simp [indicator,hh] at hdt; omega
    have htw0:A t w=false:=by
      by_contra! hh
      have htA:A t w=true:=by cases he:A t w <;> simp_all
      have hbound:=two_neighbour_union_bound A Q W u z w (hUW hu) hs hN (hQloop u) (hQdeg u) (hQW u hu) (hQnear u hu)
      dsimp only at hbound
      rw [hdz,hUdeg w hw,hw1] at hbound
      have huW':u∈nbr A w∩W:=by
        have hwu:w∈nbr A u∩W:=by rw [hN]; simp
        simp [nbr,hs w u,(mem_filter.mp (mem_inter.mp hwu).1).2,hUW hu]
      have hsub:({u,t}:Finset (Fin n))⊆(nbr A z∩W)∩(nbr A w∩W):=by
        intro q hq
        simp only [mem_insert,mem_singleton] at hq
        rcases hq with he|he
        · subst q; exact mem_inter.mpr ⟨huNz,huW'⟩
        · subst q; exact mem_inter.mpr ⟨(mem_erase.mp htN).2,by simp [nbr,hs w t,htA,htW]⟩
      have hc:=card_le_card hsub
      rw [card_pair htu.symm] at hc
      omega
    exact ⟨t,htU,w,hw,htw,htw0,ht1,hw1,hRest t w htU hw htw ht1 hw1⟩
  · have hz1:h z=1:=by omega
    have hw1:h w=1:=by omega
    exact ⟨z,hz,w,hw,hne,hzw,hz1,hw1,hRest z w hz hw hne hz1 hw1⟩
#print axioms k5_two_hubs
end ShapeReduction
