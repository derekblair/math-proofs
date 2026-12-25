import RigidityOriginal
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem degree_two_no_support_contradiction
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) (W U:Finset (Fin n))
    (h:Fin n→ℕ) (u z w:Fin n) {k ex:ℕ}
    (hk:6≤k) (hUW:U⊆W) (hu:u∈U) (hz:z∈U) (hw:w∈U)
    (_h0:h u=0) (hzle:h z≤h w) (hne:z≠w)
    (hN:nbr A u∩W={z,w}) (hzw:A z w=false)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (_hAQ:∀ x y,A x y=true→Q x y)
    (hQloop:∀ x,¬Q x x) (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQW:∀ x∈U,∀ y,Q x y→y∈W) (hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ y∈W,(nbr A y∩W).card=h y+1+indicator (y∈U))
    (hex:(∑ y∈W,h y)≤2*ex) (hsmall:2*ex≤k-3)
    (hbase:k≤h z+h w+4) : False := by
  let B:Finset (Fin n):={z,w}
  let R:=W\B
  let s:=h z+h w+4-k
  let N:=nbr A z∩W
  let F:=fun y:Fin n=>(nbr A y∩W)\insert z (insert w N)
  have hBW:B⊆W:=by intro x hx; simp only [B,mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl; exact hUW hz; exact hUW hw
  have hBR:Disjoint B R:=by apply Finset.disjoint_left.mpr; intro x hx hy; exact (mem_sdiff.mp hy).2 hx
  have hpart:B∪R=W:=union_sdiff_of_subset hBW
  have hsum:=congrArg (fun X:Finset (Fin n)=>∑ y∈X,h y) hpart
  rw [sum_union hBR] at hsum
  change (∑ y∈({z,w}:Finset (Fin n)),h y)+(∑ y∈R,h y)=_ at hsum
  rw [sum_pair hne] at hsum
  have hsEq:h z+h w+4=k+s:=by dsimp [s]; omega
  have hs1:s≤1:=by omega
  have hRsmall:∑ y∈R,h y≤1-s:=by omega
  have hsix:k=6→s=0∧(∑ y∈R,h y)=0:=by intro he; omega
  have hRdeg:∀ y∈R,h y≤1-s:=by
    intro y hy
    have hh:=single_le_sum (f:=h) (fun _ _=>Nat.zero_le _) hy
    omega
  have hvdeg:∀ y∈U,(nbr A y∩W).card=h y+2:=by intro y hy; rw [hdeg y (hUW hy)]; simp [indicator,hy]
  have hNsize:N.card=h z+2:=hvdeg z hz
  have hzN:z∉N:=by simp [N,nbr,hl]
  have hwN:w∉N:=by simp [N,nbr,hzw]
  have hzu:u∈N:=by
    have hzA:z∈nbr A u∩W:=by rw [hN]; simp
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [hs]; exact (mem_filter.mp (mem_inter.mp hzA).1).2⟩,hUW hu⟩
  have hFcap:∀ y∈N,(F y).card≤2*h y:=by
    intro y hy
    by_cases hhy:h y=0
    · have he:F y=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨htW,htout⟩:=mem_sdiff.mp ht
        have htneZ:t≠z:=fun h=>htout (h.symm ▸ mem_insert_self z (insert w N))
        have htneW:t≠w:=fun h=>htout (h.symm ▸ mem_insert_of_mem (mem_insert_self w N))
        have htR:t∈R:=mem_sdiff.mpr ⟨(mem_inter.mp htW).2,by simp [B,htneZ,htneW]⟩
        have hzY:z∈nbr A y∩W:=by simp [nbr,hs y z,(mem_filter.mp (mem_inter.mp hy).1).2,hUW hz]
        have hpair:({z,t}:Finset (Fin n))⊆nbr A y∩W:=by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
        have hcard:=card_le_card hpair
        rw [card_pair htneZ.symm] at hcard
        have hdy:=hdeg y (mem_inter.mp hy).2
        by_cases hyU:y∈U
        · have hdy':(nbr A y∩W).card=2:=by rw [hvdeg y hyU,hhy]
          have hEq:({z,t}:Finset (Fin n))=nbr A y∩W:=eq_of_subset_of_card_le hpair (by rw [card_pair htneZ.symm,hdy'])
          have hneed:=ShapeANoHub.W_neighbour_sum A Q W y (hUW hyU) hs hl (hQloop y) (hQdeg y) (hQW y hyU) (hQnear y hyU)
          rw [←hEq,sum_pair htneZ.symm,hvdeg z hz] at hneed
          have htdeg:=hdeg t (mem_inter.mp htW).2
          have hth:=hRdeg t htR
          have ht0:k=6→h t=0:=by
            intro he
            have hh:=hsix he
            have h1:=single_le_sum (f:=h) (fun _ _=>Nat.zero_le _) htR
            omega
          by_cases htU:t∈U <;> simp [indicator,htU] at htdeg <;> by_cases hk6:k=6 <;> omega
        · simp [indicator,hyU,hhy] at hdy
          omega
      simp [he]
    · have hyR:y∈R:=mem_sdiff.mpr ⟨(mem_inter.mp hy).2,by
        intro he
        rcases mem_insert.mp he with he|he
        · exact hzN (he ▸ hy)
        · exact hwN (mem_singleton.mp he ▸ hy)⟩
      have hh:=hRdeg y hyR
      have hy1:h y=1:=by omega
      have hzY:z∈nbr A y∩W:=by simp [nbr,hs y z,(mem_filter.mp (mem_inter.mp hy).1).2,hUW hz]
      have hsub:insert z (F y)⊆nbr A y∩W:=by
        intro t ht
        rcases mem_insert.mp ht with he|ht
        · exact he ▸ hzY
        · exact (mem_sdiff.mp ht).1
      have hzF:z∉F y:=fun he=>(mem_sdiff.mp he).2 (mem_insert_self _ _)
      have hc:=card_le_card hsub
      rw [card_insert_of_notMem hzF] at hc
      have hd:=hdeg y (mem_inter.mp hy).2
      by_cases hyU:y∈U <;> simp [indicator,hyU] at hd <;> omega
  have hQsub:univ.filter (Q z)⊆insert w (N∪N.biUnion F):=by
    intro y hy
    have hq:Q z y:=(mem_filter.mp hy).2
    have hyW:=hQW z hz y hq
    have hyne:y≠z:=fun he=>hQloop z (he ▸ hq)
    by_cases hyw:y=w
    · simp [hyw]
    · by_cases hyN:y∈N
      · exact mem_insert_of_mem (mem_union_left _ hyN)
      · rcases hQnear z hz y hq with he|he|⟨v,hvW,hzv,hvy⟩
        · exact (hyne he.symm).elim
        · exact (hyN (by simp [N,nbr,he,hyW])).elim
        · have hvN:v∈N:=by simp [N,nbr,hzv,hvW]
          exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨v,hvN,mem_sdiff.mpr ⟨by simp [nbr,hvy,hyW],by simp [hyne,hyw,hyN]⟩⟩))
  have hC:=card_le_card hQsub
  rw [hQdeg] at hC
  have hI:=card_insert_le (s:=N∪N.biUnion F) (a:=w)
  have hUN:=card_union_le (s:=N) (t:=N.biUnion F)
  have hB:=card_biUnion_le (s:=N) (t:=F)
  have hFsum:=sum_le_sum hFcap
  rw [←mul_sum] at hFsum
  have hNsub:N⊆R:=by
    intro y hy
    refine mem_sdiff.mpr ⟨(mem_inter.mp hy).2,?_⟩
    intro he
    rcases mem_insert.mp he with he|he
    · exact hzN (he ▸ hy)
    · exact hwN (mem_singleton.mp he ▸ hy)
  have hNh:=sum_le_sum_of_subset_of_nonneg hNsub (f:=h) (fun _ _ _=>Nat.zero_le _)
  have hfinal:k≤h z+2+1+2*(1-s):=by omega
  by_cases hk6:k=6
  · have hh:=hsix hk6; omega
  · omega
#print axioms degree_two_no_support_contradiction
end ShapeReduction
