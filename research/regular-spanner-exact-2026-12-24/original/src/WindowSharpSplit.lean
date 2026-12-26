import WindowNoFullDegree
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem large_U_no_zero_sharp (A:Fin n→Fin n→Bool)
    (W U:Finset (Fin n)) (h:Fin n→ℕ) {k r T:ℕ}
    (hk:5≤k) (hU:U.card=k+1+r) (hUW:U⊆W) (hT:T=∑ x∈W,h x)
    (hpos:∀ x∈U,1≤h x) (hl:∀ x,A x x=false)
    (hdeg:∀ x∈U,(nbr A x∩W).card=h x+2)
    (hbudget:∀ x∈U,k≤(∑ z∈nbr A x∩W,h z)+2*h x+4) :
    2*k-8+r≤T := by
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
#print axioms large_U_no_zero_sharp
theorem triangle_excess_sharp {V:Type*} [DecidableEq V] (W U U0:Finset V) (h:V→ℕ) {a b c:V} {k r T μab μbc μac:ℕ}
    (hk:5≤k) (hUW:U⊆W) (hU0:U0⊆U) (hU:U.card=k+1+r)
    (hT:T=∑ x∈W,h x)
    (hpos:∀ x∈U\U0,1≤h x)
    (hab:a≠b) (hbc:b≠c) (hac:a≠c)
    (haW:a∈W) (hbW:b∈W) (hcW:c∈W)
    (hμ:μab+μbc+μac=U0.card)
    (habB:k+μab≤h a+h b+5)
    (hbcB:k+μbc≤h b+h c+5)
    (hacB:k+μac≤h a+h c+5)
    (_hr:1≤r) :
    4*k-17+r≤2*T := by
  let F:Finset V:={a,b,c}
  let U1:=U\U0
  let R:=U1\F
  let S:=U1∩F
  have hFsub:F⊆W:=by intro x hx; simp only [F,mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> assumption
  have hFcard:F.card=3:=by simp [F,card_insert_of_notMem,hab,hac,hbc]
  have hFsum:∑ x∈F,h x=h a+h b+h c:=by simp [F,sum_insert,hab,hac,hbc,add_assoc]
  have hRsub:R⊆W:=subset_trans sdiff_subset (subset_trans sdiff_subset hUW)
  have hdis:Disjoint F R:=by apply Finset.disjoint_left.mpr; intro x hx hy; exact (mem_sdiff.mp hy).2 hx
  have hsum:=sum_le_sum_of_subset_of_nonneg (union_subset hFsub hRsub) (f:=h) (fun _ _ _=>Nat.zero_le _)
  rw [sum_union hdis,hFsum,←hT] at hsum
  change h a+h b+h c+(∑ x∈R,h x)≤T at hsum
  have hRlow:∀ x∈R,1≤h x:=fun x hx=>hpos x (mem_sdiff.mp hx).1
  have hRs:=sum_le_sum hRlow
  rw [sum_const,nsmul_eq_mul,mul_one] at hRs
  change R.card≤∑ x∈R,h x at hRs
  have hU1:=card_sdiff_add_card_eq_card hU0
  change U1.card+U0.card=U.card at hU1
  rw [hU] at hU1
  have hRS:=card_sdiff_add_card_inter U1 F
  change R.card+S.card=U1.card at hRS
  have hSc:=card_le_card (inter_subset_right : S⊆F)
  rw [hFcard] at hSc
  change S.card≤3 at hSc
  omega
#print axioms triangle_excess_sharp

theorem window_sharp_or_disjoint_pairs {n:ℕ} (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (h:Fin n→ℕ) {k r T:ℕ}
    (hk:5≤k) (hWU:W=U) (hUW:U⊆W) (hU:U.card=k+1+r) (hT:T=∑ x∈W,h x) (hr:3≤r) (hrk:k-4≤r) (hEven:T%2=0)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQloop:∀ x,¬Q x x) (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQW:∀ x∈U,∀ y,Q x y→y∈W)
    (hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ v∈W,(nbr A v∩W).card≤h v+1+indicator (v∈U))
    (hUdeg:∀ x∈U,(nbr A x∩W).card=h x+2)
    (_hhcap:∀ x∈W,h x+2≤k) :
    2*k-6≤T ∨ ∃ x∈U,∃ y∈U,h x=0 ∧ h y=0 ∧ Disjoint (nbr A x∩W) (nbr A y∩W) := by
  let U0:=U.filter (fun x=>h x=0)
  let N:=fun x:Fin n=>nbr A x∩W
  let P:=U0.image N
  let μ:=fun B:Finset (Fin n)=>(U0.filter (fun x=>N x=B)).card
  have hU0:U0⊆U:=filter_subset _ _
  have hU0W:U0⊆W:=subset_trans hU0 hUW
  have hloc:∀ x∈U,k≤(∑ z∈N x,h z)+2*h x+4:=fun x hx=>U_local_excess A Q W U h x (hUW hx) hx hs hl (hQloop x) (hQdeg x) (hQW x hx) (hQnear x hx) hdeg (hUdeg x hx)
  by_cases he:U0=∅
  · left
    have hpos:∀ x∈U,1≤h x:=by
      intro x hx
      by_contra! hh
      have h0:h x=0:=by omega
      have hx0:x∈U0:=mem_filter.mpr ⟨hx,h0⟩
      rw [he] at hx0; simp at hx0
    have h:=large_U_no_zero_sharp A W U h hk hU hUW hT hpos hl hUdeg hloc
    omega
  have hUne:U0.Nonempty:=nonempty_iff_ne_empty.mpr he
  have hP:P.Nonempty:=hUne.image _
  have hcard:∀ B∈P,B.card=2:=by
    intro B hB
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hB
    change (nbr A x∩W).card=2
    rw [hUdeg x (hU0 hx),(mem_filter.mp hx).2]
  have hBW:∀ B∈P,B⊆W:=by
    intro B hB
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hB
    exact inter_subset_right
  have hpos:∀ x∈U\U0,1≤h x:=by
    intro x hx
    by_contra! hh
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,by omega⟩)
  have hmu: ∑ B∈P,μ B=U0.card:=by
    dsimp [μ,P]
    simpa using (sum_fiberwise_of_maps_to (fun x hx=>mem_image_of_mem N hx) (fun _:Fin n=>(1:ℕ)))
  have hbud:∀ B∈P,k+μ B≤∑ x∈B,h x+5:=by
    intro B hB
    obtain ⟨v,z,hvz,hB'⟩:=card_eq_two.mp (hcard B hB)
    obtain ⟨x,hx,hxB⟩:=mem_image.mp hB
    have hxN:N x={v,z}:=hxB.trans hB'
    have hvW:=hBW B hB (by rw [hB']; simp : v∈B)
    have hzW:=hBW B hB (by rw [hB']; simp : z∈B)
    have hh:=degree_two_shared_pair_budget A Q W U0 h x v z hx hU0W hvz hvW hzW hs (hQloop x) (hQdeg x) (hQW x (hU0 hx)) (hQnear x (hU0 hx))
      (fun y hy=>by have hh:=hdeg y hy; by_cases hyU:y∈U <;> simp [indicator,hyU] at hh <;> omega) hxN
    rw [hB',sum_pair hvz]
    change k+μ ({v,z}:Finset (Fin n))≤h v+h z+5 at hh
    exact hh
  have hmin:∀ B∈P,1≤μ B:=by
    intro B hB
    obtain ⟨x,hx,hxB⟩:=mem_image.mp hB
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hxB⟩⟩
  rcases pair_family_geometry P hP hcard with ⟨B,hB,C,hC,hdis⟩|⟨v,hv⟩|⟨a,b,c,hab,hbc,hac,hP'⟩
  · right
    obtain ⟨x,hx,hxB⟩:=mem_image.mp hB
    obtain ⟨y,hy,hyC⟩:=mem_image.mp hC
    exact ⟨x,hU0 hx,y,hU0 hy,(mem_filter.mp hx).2,(mem_filter.mp hy).2,by rw [show nbr A x∩W=B from hxB,show nbr A y∩W=C from hyC]; exact hdis⟩
  · left
    have hvW:v∈W:=by obtain ⟨B,hB⟩:=hP; exact hBW B hB (hv B hB)
    have hvU:v∈U:=hWU ▸ hvW
    let R:=U\insert v (N v)
    have hvN:v∉N v:=by simp [N,nbr,hl]
    have hNsub:N v⊆U:=by rw [←hWU]; exact inter_subset_right
    have hI:insert v (N v)⊆U:=insert_subset hvU hNsub
    have hrCard:R.card+(h v+3)=U.card:=by
      have hh:=card_sdiff_add_card_eq_card hI
      change R.card+(insert v (N v)).card=U.card at hh
      rw [card_insert_of_notMem hvN] at hh
      change R.card+((nbr A v∩W).card+1)=U.card at hh
      rw [hUdeg v hvU] at hh
      omega
    have hRpos:∀ x∈R,1≤h x:=by
      intro x hx
      by_contra! hn0
      have hx0:x∈U0:=mem_filter.mpr ⟨(mem_sdiff.mp hx).1,by omega⟩
      have hmem:v∈N x:=hv (N x) (mem_image_of_mem N hx0)
      have hA:A x v=true:=(mem_filter.mp (mem_inter.mp hmem).1).2
      have hxW:x∈W:=hUW (mem_sdiff.mp hx).1
      have hxN:x∈N v:=by simp [N,nbr,hs v x,hA,hxW]
      exact (mem_sdiff.mp hx).2 (mem_insert_of_mem hxN)
    have hd:v∉R:=by simp [R]
    have hRsub:R⊆W:=subset_trans sdiff_subset hUW
    have hsum:=sum_le_sum_of_subset_of_nonneg (insert_subset hvW hRsub) (f:=h) (fun _ _ _=>Nat.zero_le _)
    rw [sum_insert hd,←hT] at hsum
    have hRs:=sum_le_sum hRpos
    rw [sum_const,nsmul_eq_mul,mul_one] at hRs
    change R.card≤∑ x∈R,h x at hRs
    change h v+(∑ x∈R,h x)≤T at hsum
    rw [hU] at hrCard
    omega
  · left
    have habP:({a,b}:Finset (Fin n))∈P:=by rw [hP']; simp
    have hbcP:({b,c}:Finset (Fin n))∈P:=by rw [hP']; simp
    have hacP:({a,c}:Finset (Fin n))∈P:=by rw [hP']; simp
    have haW:=hBW _ habP (by simp : a∈({a,b}:Finset (Fin n)))
    have hbW:=hBW _ habP (by simp : b∈({a,b}:Finset (Fin n)))
    have hcW:=hBW _ hbcP (by simp : c∈({b,c}:Finset (Fin n)))
    have h1:=hbud _ habP; rw [sum_pair hab] at h1
    have h2:=hbud _ hbcP; rw [sum_pair hbc] at h2
    have h3:=hbud _ hacP; rw [sum_pair hac] at h3
    have hne1:({a,b}:Finset (Fin n))≠{b,c}:=by
      intro he
      have hh:a∈({b,c}:Finset (Fin n)):=by rw [←he]; simp
      simp [hab,hac] at hh
    have hne2:({a,b}:Finset (Fin n))≠{a,c}:=by
      intro he
      have hh:b∈({a,c}:Finset (Fin n)):=by rw [←he]; simp
      simp [hab.symm,hbc] at hh
    have hne3:({b,c}:Finset (Fin n))≠{a,c}:=by
      intro he
      have hh:b∈({a,c}:Finset (Fin n)):=by rw [←he]; simp
      simp [hab.symm,hbc] at hh
    have hμeq:μ {a,b}+μ {b,c}+μ {a,c}=U0.card:=by
      rw [hP',sum_insert (by simp [hne1,hne2]),sum_pair hne3] at hmu
      omega
    have hh:=triangle_excess_sharp W U U0 h hk hUW hU0 hU hT hpos hab hbc hac haW hbW hcW hμeq h1 h2 h3 (by omega)
    omega
#print axioms window_sharp_or_disjoint_pairs

end ShapeReduction
