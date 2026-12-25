import FourActual
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem two_large_endpoints_impossible (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:5≤k) (hn:k+4≤n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hmin:∀ x,2≤GraphClassRows.d A x)
    (a c:Fin n) (hac:a≠c)
    (h:Fin n→ℕ) (hh:∀ x,h x=GraphClassRows.d A x-2)
    (ha:h a=k-4) (hc:h c=k-4)
    (hzero:∀ x∉({a,c}:Finset (Fin n)),h x=0) : False := by
  let U:=univ\({a,c}:Finset (Fin n))
  let X:=U\nbr A c
  let N:=fun x=>nbr A x
  have hdeg:∀ v,(N v).card=h v+2:=by
    intro v
    dsimp [N]
    rw [nbr_card,hh]
    have hm:=hmin v
    omega
  have hUdeg:∀ v∈U,(N v).card=2:=by
    intro v hv
    rw [hdeg,hzero v (mem_sdiff.mp hv).2]
  have hUcard:U.card=n-2:=by rw [card_sdiff_of_subset (subset_univ _),card_pair hac,card_univ,Fintype.card_fin]
  have hNc:(N c).card=k-2:=by rw [hdeg,hc]; omega
  have hNa:(N a).card=k-2:=by rw [hdeg,ha]; omega
  have hXbig: k+1≤X.card+k-2:=by
    have hh:=card_sdiff_add_card_inter U (N c)
    change X.card+(U∩N c).card=U.card at hh
    have hle:=card_le_card (inter_subset_right : U∩N c⊆N c)
    rw [hUcard] at hh
    rw [hNc] at hle
    omega
  have hhit:∀ x∈U,a∈N x∨c∈N x:=by
    intro x hx
    obtain ⟨v,z,hvz,hN⟩:=card_eq_two.mp (hUdeg x hx)
    have hbud:=U_local_excess A Q univ univ h x (mem_univ _) (mem_univ _) hs hl (hQloop x) (hQdeg x)
      (fun _ _=>mem_univ _) (hcover x)
      (fun y _=>by rw [inter_univ,hdeg]; simp [indicator]) (by rw [inter_univ,hdeg])
    simp only [inter_univ] at hbud
    change k≤(∑ z∈N x,h z)+2*h x+4 at hbud
    rw [hN,sum_pair hvz,hzero x (mem_sdiff.mp hx).2] at hbud
    by_contra! hno
    have hv0:h v=0:=hzero v (by
      intro he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact hno.1 (by rw [hN]; simp)
      · exact hno.2 (by rw [hN]; simp))
    have hz0:h z=0:=hzero z (by
      intro he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact hno.1 (by rw [hN]; simp)
      · exact hno.2 (by rw [hN]; simp))
    omega
  have hXQ:∀ x∈X,Q c x:=by
    intro x hx
    have hxU:x∈U:=(mem_sdiff.mp hx).1
    have hxc:x∉N c:=(mem_sdiff.mp hx).2
    have hcX:c∉N x:=by
      intro h
      exact hxc (by simp [N,nbr,hs c x,(mem_filter.mp h).2])
    have haX:a∈N x:=(hhit x hxU).resolve_right hcX
    have hNex:∃ z,a≠z∧N x={a,z}:=by
      obtain ⟨v,z,hvz,hpair⟩:=card_eq_two.mp (hUdeg x hxU)
      rw [hpair] at haX
      rcases mem_insert.mp haX with rfl|he
      · exact ⟨z,hvz,hpair⟩
      · have he':a=z:=mem_singleton.mp he
        subst z
        exact ⟨v,hvz.symm,by simpa [pair_comm] using hpair⟩
    obtain ⟨z,haz,hNz⟩:=hNex
    have hXz:A x z=true:=(mem_filter.mp (show z∈N x by rw [hNz]; simp)).2
    have hzC:z≠c:=fun he=>hcX (he ▸ (show z∈N x by rw [hNz]; simp))
    have hzU:z∈U:=by simp [U,haz.symm,hzC]
    have hxz:x∈N z:=by simp [N,nbr,hs z x,hXz]
    have hxa:x∈N a:=by simp [N,nbr,hs a x,(mem_filter.mp haX).2]
    have hza:a∉N z:=by
      intro haZ
      have hax:a≠x:=by intro he; exact (mem_sdiff.mp hxU).2 (by simp [he])
      have hNz':N z={x,a}:=by
        symm
        apply eq_of_subset_of_card_le
        · intro v hv; simp only [mem_insert,mem_singleton] at hv; rcases hv with rfl|rfl <;> assumption
        · rw [card_pair hax.symm,hUdeg z hzU]
      have hsub:univ.filter (Q x)⊆insert a ((N a).erase x):=by
        intro y hy
        have hq:Q x y:=(mem_filter.mp hy).2
        have hyne:y≠x:=fun he=>hQloop x (he ▸ hq)
        have hza':z∈N a:=by simp [N,nbr,hs a z,(mem_filter.mp haZ).2]
        rcases hcover x y hq with he|he|⟨u,_,hxu,huy⟩
        · exact (hyne he.symm).elim
        · have hyN:y∈N x:=by simp [N,nbr,he]
          rw [hNz] at hyN
          rcases mem_insert.mp hyN with he|he
          · exact mem_insert.mpr (Or.inl he)
          · exact mem_insert_of_mem (mem_erase.mpr ⟨hyne,mem_singleton.mp he ▸ hza'⟩)
        · have huN:u∈N x:=by simp [N,nbr,hxu]
          rw [hNz] at huN
          rcases mem_insert.mp huN with rfl|he
          · exact mem_insert_of_mem (mem_erase.mpr ⟨hyne,by simp [N,nbr,huy]⟩)
          · have he':u=z:=mem_singleton.mp he
            subst u
            have hyN:y∈N z:=by simp [N,nbr,huy]
            rw [hNz'] at hyN
            rcases mem_insert.mp hyN with he|he
            · exact (hyne he).elim
            · exact mem_insert.mpr (Or.inl (mem_singleton.mp he))
      have hcard:=card_le_card hsub
      rw [hQdeg] at hcard
      have h1:=card_insert_le (s:=(N a).erase x) (a:=a)
      rw [card_erase_of_mem hxa,hNa] at h1
      omega
    have hzc:c∈N z:=(hhit z hzU).resolve_left hza
    have hxnc:x≠c:=by intro h; exact (mem_sdiff.mp hxU).2 (by simp [h])
    have hNz':N z={x,c}:=by
      symm
      apply eq_of_subset_of_card_le
      · intro v hv; simp only [mem_insert,mem_singleton] at hv; rcases hv with rfl|rfl <;> assumption
      · rw [card_pair hxnc,hUdeg z hzU]
    let B:=insert c (insert z (insert a ((N a).erase x)))
    have hsub:univ.filter (Q x)⊆B:=by
      intro y hy
      have hq:Q x y:=(mem_filter.mp hy).2
      have hyne:y≠x:=fun he=>hQloop x (he ▸ hq)
      rcases hcover x y hq with he|he|⟨u,_,hxu,huy⟩
      · exact (hyne he.symm).elim
      · have hyN:y∈N x:=by simp [N,nbr,he]
        rw [hNz] at hyN
        rcases mem_insert.mp hyN with he|he
        · simp [B,he]
        · simp [B,mem_singleton.mp he]
      · have huN:u∈N x:=by simp [N,nbr,hxu]
        rw [hNz] at huN
        rcases mem_insert.mp huN with rfl|he
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hyne,by simp [N,nbr,huy]⟩)))
        · have he':u=z:=mem_singleton.mp he
          subst u
          have hyN:y∈N z:=by simp [N,nbr,huy]
          rw [hNz'] at hyN
          rcases mem_insert.mp hyN with he|he
          · exact (hyne he).elim
          · simp [B,mem_singleton.mp he]
    have hBupper:B.card≤k:=by
      have h1:=card_insert_le (s:=(N a).erase x) (a:=a)
      have h2:=card_insert_le (s:=insert a ((N a).erase x)) (a:=z)
      have h3:=card_insert_le (s:=insert z (insert a ((N a).erase x))) (a:=c)
      rw [card_erase_of_mem hxa,hNa] at h1
      change B.card≤_ at h3
      omega
    have hEq:univ.filter (Q x)=B:=eq_of_subset_of_card_le hsub (by rw [hQdeg]; exact hBupper)
    have hcM:c∈univ.filter (Q x):=by rw [hEq]; simp [B]
    exact (hQsym x c).mp (mem_filter.mp hcM).2
  have hDis:Disjoint X (N c):=Finset.disjoint_left.mpr (fun _ hx hy=>(mem_sdiff.mp hx).2 hy)
  have hSub:X∪N c⊆univ.filter (Q c):=by
    intro v hv
    rcases mem_union.mp hv with hx|hy
    · exact mem_filter.mpr ⟨mem_univ _,hXQ v hx⟩
    · exact mem_filter.mpr ⟨mem_univ _,hAQ _ _ (mem_filter.mp hy).2⟩
  have hcard:=card_le_card hSub
  rw [card_union_of_disjoint hDis,hQdeg,hNc] at hcard
  omega
#print axioms two_large_endpoints_impossible
end ShapeReduction
