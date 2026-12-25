import ShapeBindB
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem U_local_excess (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (h:Fin n→ℕ) (x:Fin n) {k:ℕ}
    (hx:x∈W) (hxU:x∈U)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQloop:¬Q x x) (hQdeg:(univ.filter (Q x)).card=k)
    (hQW:∀ y,Q x y→y∈W) (hQnear:∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ v∈W,(nbr A v∩W).card≤h v+1+indicator (v∈U))
    (hxdeg:(nbr A x∩W).card=h x+2) :
    k≤(∑ z∈nbr A x∩W,h z)+2*h x+4 := by
  have hb:=U_overlap_budget A Q W U h x hx hxU hs hl hQloop hQdeg hQW hQnear hdeg hxdeg
  dsimp only at hb
  have hh:=card_le_card (inter_subset_left : (nbr A x∩W)∩U⊆nbr A x∩W)
  omega
#print axioms U_local_excess

theorem degree_two_shared_pair_budget (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U0:Finset (Fin n)) (h:Fin n→ℕ) (x v z:Fin n) {k:ℕ}
    (hx:x∈U0) (hU0:U0⊆W) (_hne:v≠z)
    (hv:v∈W) (hz:z∈W)
    (hs:∀ x y,A x y=A y x)
    (hQloop:¬Q x x) (hQdeg:(univ.filter (Q x)).card=k)
    (hQW:∀ y,Q x y→y∈W) (hQnear:∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ y∈W,(nbr A y∩W).card≤h y+2)
    (hxN:nbr A x∩W={v,z}) :
    let P:=U0.filter (fun y=>nbr A y∩W={v,z})
    k+P.card≤h v+h z+5 := by
  let P:=U0.filter (fun y=>nbr A y∩W={v,z})
  let V:=nbr A v∩W
  let Z:=nbr A z∩W
  have hP:P⊆V∩Z:=by
    intro y hy
    obtain ⟨hy0,hyN⟩:=mem_filter.mp hy
    have hvN:v∈nbr A y∩W:=by rw [hyN]; simp
    have hzN:z∈nbr A y∩W:=by rw [hyN]; simp
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [hs]; exact (mem_filter.mp (mem_inter.mp hvN).1).2⟩,hU0 hy0⟩,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [hs]; exact (mem_filter.mp (mem_inter.mp hzN).1).2⟩,hU0 hy0⟩⟩
  have hxP:x∈P:=mem_filter.mpr ⟨hx,hxN⟩
  have hxVZ:x∈V∪Z:=mem_union_left _ (mem_inter.mp (hP hxP)).1
  have hQsub:univ.filter (Q x)⊆insert v (insert z ((V∪Z).erase x)):=by
    intro y hy
    have hq:Q x y:=(mem_filter.mp hy).2
    have hyW:=hQW y hq
    have hyne:y≠x:=fun he=>hQloop (he ▸ hq)
    rcases hQnear y hq with he|he|⟨u,huW,hxu,huy⟩
    · exact (hyne he.symm).elim
    · have hyN:y∈nbr A x∩W:=by simp [nbr,he,hyW]
      rw [hxN] at hyN
      rcases mem_insert.mp hyN with he|he
      · simp [he]
      · simp [mem_singleton.mp he]
    · have huN:u∈nbr A x∩W:=by simp [nbr,hxu,huW]
      rw [hxN] at huN
      have hmem:y∈V∪Z:=by
        rcases mem_insert.mp huN with he|he
        · subst u; exact mem_union_left _ (by simp [V,nbr,huy,hyW])
        · have h':u=z:=mem_singleton.mp he
          subst u; exact mem_union_right _ (by simp [Z,nbr,huy,hyW])
      exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hyne,hmem⟩))
  have hc:=card_le_card hQsub
  rw [hQdeg] at hc
  have h1:=card_insert_le (s:=insert z ((V∪Z).erase x)) (a:=v)
  have h2:=card_insert_le (s:=(V∪Z).erase x) (a:=z)
  have h3:=card_union_add_card_inter V Z
  have h4:=card_le_card hP
  have h5:=hdeg v hv
  have h6:=hdeg z hz
  rw [card_erase_of_mem hxVZ] at h2
  change V.card≤h v+2 at h5
  change Z.card≤h z+2 at h6
  have hpos:=card_pos.mpr ⟨x,hxVZ⟩
  change k+P.card≤h v+h z+5
  omega
#print axioms degree_two_shared_pair_budget
theorem large_U_no_zero (A:Fin n→Fin n→Bool)
    (W U:Finset (Fin n)) (h:Fin n→ℕ) {k r T:ℕ}
    (hU:U.card=k+1+r) (hUW:U⊆W) (hT:T=∑ x∈W,h x)
    (hpos:∀ x∈U,1≤h x) (hl:∀ x,A x x=false)
    (hdeg:∀ x∈U,(nbr A x∩W).card=h x+2)
    (hbudget:∀ x∈U,k≤(∑ z∈nbr A x∩W,h z)+2*h x+4) :
    2*k-8≤T := by
  by_cases he:∃ x∈U,h x=1
  · obtain ⟨x,hx,hx1⟩:=he
    let N:=nbr A x∩W
    let R:=U\insert x N
    have hxN:x∉N:=by simp [N,nbr,hl]
    have hNcard:N.card=3:=by dsimp [N]; rw [hdeg x hx,hx1]
    have hdis:Disjoint (insert x N) R:=by
      apply Finset.disjoint_left.mpr; intro y hy hz; exact (mem_sdiff.mp hz).2 hy
    have hsub:(insert x N)∪R⊆W:=by
      apply union_subset
      · intro y hy; rcases mem_insert.mp hy with he|hy
        · exact he ▸ hUW hx
        · exact (mem_inter.mp hy).2
      · exact subset_trans sdiff_subset hUW
    have hsum:=sum_le_sum_of_subset_of_nonneg hsub (f:=h) (fun _ _ _=>Nat.zero_le _)
    rw [sum_union hdis,sum_insert hxN,←hT,hx1] at hsum
    have hRs:=sum_le_sum (fun y (hy:y∈R)=>hpos y (mem_sdiff.mp hy).1)
    rw [sum_const,nsmul_eq_mul,mul_one] at hRs
    change R.card≤∑ y∈R,h y at hRs
    have hsubU:U⊆insert x N∪R:=by
      intro y hy
      by_cases h:y∈insert x N
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hy,h⟩)
    have hu:=card_le_card hsubU
    rw [card_union_of_disjoint hdis,card_insert_of_notMem hxN,hNcard,hU] at hu
    have hh:=hbudget x hx
    change k≤(∑ z∈N,h z)+2*h x+4 at hh
    omega
  · have h2:∀ x∈U,2≤h x:=by
      intro x hx
      have h1:=hpos x hx
      have hne:h x≠1:=fun he'=>he ⟨x,hx,he'⟩
      omega
    have hsum:=sum_le_sum h2
    rw [sum_const,nsmul_eq_mul,hU] at hsum
    have hsub:=sum_le_sum_of_subset_of_nonneg hUW (f:=h) (fun _ _ _=>Nat.zero_le _)
    rw [←hT] at hsub
    change (k+1+r)*2≤∑ x∈U,h x at hsum
    omega
#print axioms large_U_no_zero
end ShapeReduction
