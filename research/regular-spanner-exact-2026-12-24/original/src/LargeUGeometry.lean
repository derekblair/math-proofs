import LargeU1
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {V:Type*} [DecidableEq V]
theorem pair_family_geometry (P:Finset (Finset V))
    (hP:P.Nonempty) (hcard:∀ B∈P,B.card=2) :
    (∃ B∈P,∃ C∈P,Disjoint B C) ∨
    (∃ v:V,∀ B∈P,v∈B) ∨
    (∃ a b c:V,a≠b∧b≠c∧a≠c∧P={{a,b},{b,c},{a,c}}) := by
  by_cases hd:∃ B∈P,∃ C∈P,Disjoint B C
  · exact Or.inl hd
  · right
    have hmeet:∀ B∈P,∀ C∈P,(B∩C).Nonempty:=by
      intro B hB C hC
      by_contra! h
      have h0:B∩C=∅:=h
      exact hd ⟨B,hB,C,hC,disjoint_iff_inter_eq_empty.mpr h0⟩
    by_cases hc:∃ v:V,∀ B∈P,v∈B
    · exact Or.inl hc
    · right
      obtain ⟨B,hB⟩:=hP
      obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp (hcard B hB)
      push Not at hc
      obtain ⟨C,hC,haC⟩:=hc a
      obtain ⟨x,hx⟩:=hmeet {a,b} hB C hC
      have hxb:x=b:=by
        have hh: x∈({a,b}:Finset V):=(mem_inter.mp hx).1
        rcases mem_insert.mp hh with he|he
        · exact (haC (he ▸ (mem_inter.mp hx).2)).elim
        · exact mem_singleton.mp he
      have hbC:b∈C:=hxb ▸ (mem_inter.mp hx).2
      have hCard:(C.erase b).card=1:=by rw [card_erase_of_mem hbC,hcard C hC]
      obtain ⟨c,hc'⟩:=card_eq_one.mp hCard
      have hmem:c∈C.erase b:=by rw [hc']; simp
      have hcC:c∈C:=(mem_erase.mp hmem).2
      have hbc:b≠c:=fun he=>(mem_erase.mp hmem).1 he.symm
      have hac:a≠c:=fun he=>haC (he.symm ▸ hcC)
      have hBC:C={b,c}:=by rw [←insert_erase hbC,hc']
      rw [hBC] at hC
      obtain ⟨E,hE,hbE⟩:=hc b
      obtain ⟨u,hu⟩:=hmeet {a,b} hB E hE
      have haE:a∈E:=by
        rcases mem_insert.mp (mem_inter.mp hu).1 with he|he
        · exact he ▸ (mem_inter.mp hu).2
        · exact (hbE (mem_singleton.mp he ▸ (mem_inter.mp hu).2)).elim
      obtain ⟨v,hv⟩:=hmeet {b,c} hC E hE
      have hcE:c∈E:=by
        rcases mem_insert.mp (mem_inter.mp hv).1 with he|he
        · exact (hbE (he ▸ (mem_inter.mp hv).2)).elim
        · exact mem_singleton.mp he ▸ (mem_inter.mp hv).2
      have hsub:({a,c}:Finset V)⊆E:=by intro y hy; simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl <;> assumption
      have hEC:({a,c}:Finset V)=E:=eq_of_subset_of_card_le hsub (by rw [card_pair hac,hcard E hE])
      rw [←hEC] at hE
      refine ⟨a,b,c,hab,hbc,hac,?_⟩
      ext F
      constructor
      · intro hF
        obtain ⟨w,hw⟩:=hmeet {a,b} hB F hF
        rcases mem_insert.mp (mem_inter.mp hw).1 with he|he
        · have haF:a∈F:=he ▸ (mem_inter.mp hw).2
          obtain ⟨y,hy⟩:=hmeet {b,c} hC F hF
          rcases mem_insert.mp (mem_inter.mp hy).1 with he'|he'
          · have hbF:b∈F:=he' ▸ (mem_inter.mp hy).2
            have hsub':({a,b}:Finset V)⊆F:=by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
            have hEq:({a,b}:Finset V)=F:=eq_of_subset_of_card_le hsub' (by rw [card_pair hab,hcard F hF])
            rw [←hEq]; exact mem_insert_self _ _
          · have hcF:c∈F:=mem_singleton.mp he' ▸ (mem_inter.mp hy).2
            have hsub':({a,c}:Finset V)⊆F:=by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
            have hEq:({a,c}:Finset V)=F:=eq_of_subset_of_card_le hsub' (by rw [card_pair hac,hcard F hF])
            rw [←hEq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        · have hbF:b∈F:=mem_singleton.mp he ▸ (mem_inter.mp hw).2
          obtain ⟨y,hy⟩:=hmeet {a,c} hE F hF
          rcases mem_insert.mp (mem_inter.mp hy).1 with he'|he'
          · have haF:a∈F:=he' ▸ (mem_inter.mp hy).2
            have hsub':({a,b}:Finset V)⊆F:=by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
            have hEq:({a,b}:Finset V)=F:=eq_of_subset_of_card_le hsub' (by rw [card_pair hab,hcard F hF])
            rw [←hEq]; exact mem_insert_self _ _
          · have hcF:c∈F:=mem_singleton.mp he' ▸ (mem_inter.mp hy).2
            have hsub':({b,c}:Finset V)⊆F:=by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
            have hEq:({b,c}:Finset V)=F:=eq_of_subset_of_card_le hsub' (by rw [card_pair hbc,hcard F hF])
            rw [←hEq]; exact mem_insert_of_mem (mem_insert_self _ _)
      · intro hF
        simp only [mem_insert,mem_singleton] at hF
        rcases hF with rfl|rfl|rfl <;> assumption
#print axioms pair_family_geometry
theorem two_disjoint_pairs_excess (W B C:Finset V) (h:V→ℕ) {k T:ℕ}
    (hBW:B⊆W) (hCW:C⊆W) (hdis:Disjoint B C)
    (hT:T=∑ x∈W,h x)
    (hB:k≤(∑ x∈B,h x)+4) (hC:k≤(∑ x∈C,h x)+4) :
    2*k-8≤T := by
  have hsub:B∪C⊆W:=union_subset hBW hCW
  have hh:=sum_le_sum_of_subset_of_nonneg hsub (f:=h) (fun _ _ _=>Nat.zero_le _)
  rw [sum_union hdis,←hT] at hh
  omega
#print axioms two_disjoint_pairs_excess

theorem triangle_excess (W U U0:Finset V) (h:V→ℕ) {a b c:V} {k r T μab μbc μac:ℕ}
    (hUW:U⊆W) (hU0:U0⊆U) (hU:U.card=k+1+r)
    (hT:T=∑ x∈W,h x)
    (hpos:∀ x∈U\U0,1≤h x)
    (hab:a≠b) (hbc:b≠c) (hac:a≠c)
    (haW:a∈W) (hbW:b∈W) (hcW:c∈W)
    (hμ:μab+μbc+μac=U0.card)
    (habB:k+μab≤h a+h b+5)
    (hbcB:k+μbc≤h b+h c+5)
    (hacB:k+μac≤h a+h c+5)
    (hr:1≤r) :
    2*k-8≤T := by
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
#print axioms triangle_excess
theorem common_hub_large_j_excess (W U U0 F:Finset V) (h:V→ℕ) (v:V) (μ:V→ℕ)
    {k r j T:ℕ}
    (hUW:U⊆W) (hU0:U0⊆U) (hU:U.card=k+1+r)
    (hT:T=∑ x∈W,h x) (hpos:∀ x∈U\U0,1≤h x)
    (hvW:v∈W) (hF: F⊆W) (hvF:v∉F) (hFne:F.Nonempty)
    (hμ:∑ x∈F,μ x=U0.card) (hj:4≤j) (hv:h v+2+j=k)
    (hbound:∀ x∈F,j-3+μ x≤h x) :
    2*k-6+r≤T := by
  let B:=insert v F
  let U1:=U\U0
  let R:=U1\B
  have hBsub:B⊆W:=by intro x hx; rcases mem_insert.mp hx with rfl|hx; exact hvW; exact hF hx
  have hRsub:R⊆W:=subset_trans sdiff_subset (subset_trans sdiff_subset hUW)
  have hdis:Disjoint B R:=by apply Finset.disjoint_left.mpr; intro x hx hy; exact (mem_sdiff.mp hy).2 hx
  have hsum:=sum_le_sum_of_subset_of_nonneg (union_subset hBsub hRsub) (f:=h) (fun _ _ _=>Nat.zero_le _)
  rw [sum_union hdis,←hT] at hsum
  change (∑ x∈insert v F,h x)+(∑ x∈R,h x)≤T at hsum
  rw [sum_insert hvF] at hsum
  have hRlow:=sum_le_sum (fun x (hx:x∈R)=>hpos x (mem_sdiff.mp hx).1)
  rw [sum_const,nsmul_eq_mul,mul_one] at hRlow
  change R.card≤∑ x∈R,h x at hRlow
  have hU1:=card_sdiff_add_card_eq_card hU0
  change U1.card+U0.card=U.card at hU1
  rw [hU] at hU1
  have hR:=card_sdiff_add_card_inter U1 B
  change R.card+(U1∩B).card=U1.card at hR
  have hbc:=card_le_card (inter_subset_right : U1∩B⊆B)
  change (U1∩B).card≤(insert v F).card at hbc
  rw [card_insert_of_notMem hvF] at hbc
  have hh:=sum_le_sum hbound
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hμ] at hh
  change F.card*(j-3)+U0.card≤∑ x∈F,h x at hh
  have hq:=card_pos.mpr hFne
  have hprod:F.card*(j-3)≥F.card+(j-4):=by
    have he:j-3=1+(j-4):=by omega
    rw [he,Nat.mul_add,Nat.mul_one]
    have hh:=Nat.mul_le_mul_right (j-4) hq
    omega
  omega
#print axioms common_hub_large_j_excess
theorem pair_star_other_ends (P:Finset (Finset V)) (v:V)
    (hP:P.Nonempty) (hcard:∀ B∈P,B.card=2) (hv:∀ B∈P,v∈B) :
    let F:=(P.biUnion id).erase v
    F.Nonempty ∧ v∉F ∧ F.image (fun x=>({v,x}:Finset V))=P ∧
    (↑F:Set V).InjOn (fun x=>({v,x}:Finset V)) := by
  let F:=(P.biUnion id).erase v
  have hEq: F.image (fun x=>({v,x}:Finset V))=P:=by
    ext B
    constructor
    · intro hB
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hB
      obtain ⟨hxv,hxP⟩:=mem_erase.mp hx
      obtain ⟨C,hC,hxC⟩:=mem_biUnion.mp hxP
      have hsub:({v,x}:Finset V)⊆C:=by intro y hy; simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl; exact hv C hC; exact hxC
      have he:({v,x}:Finset V)=C:=eq_of_subset_of_card_le hsub (by rw [card_pair hxv.symm,hcard C hC])
      rwa [he]
    · intro hB
      have hc:(B.erase v).card=1:=by rw [card_erase_of_mem (hv B hB),hcard B hB]
      obtain ⟨x,hx⟩:=card_eq_one.mp hc
      have hx':x∈B.erase v:=by rw [hx]; simp
      refine mem_image.mpr ⟨x,mem_erase.mpr ⟨(mem_erase.mp hx').1,mem_biUnion.mpr ⟨B,hB,(mem_erase.mp hx').2⟩⟩,?_⟩
      rw [←hx,insert_erase (hv B hB)]
  have hne:F.Nonempty:=by
    have hh:=hP
    rw [←hEq] at hh
    exact Nonempty.of_image hh
  have hvF:v∉F:=by simp [F]
  refine ⟨hne,hvF,hEq,?_⟩
  intro x hx y hy he
  change ({v,x}:Finset V)={v,y} at he
  have hm:x∈({v,y}:Finset V):=by rw [←he]; simp
  rcases mem_insert.mp hm with h|h
  · exact (hvF (h ▸ hx)).elim
  · exact mem_singleton.mp h
#print axioms pair_star_other_ends
theorem large_U_small_hub_or_bound {n:ℕ} (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (h:Fin n→ℕ) {k r T:ℕ}
    (hUW:U⊆W) (hU:U.card=k+1+r) (hT:T=∑ x∈W,h x) (hr:1≤r)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQloop:∀ x,¬Q x x) (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQW:∀ x∈U,∀ y,Q x y→y∈W)
    (hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ v∈W,(nbr A v∩W).card≤h v+1+indicator (v∈U))
    (hUdeg:∀ x∈U,(nbr A x∩W).card=h x+2)
    (hhcap:∀ x∈W,h x+2≤k) :
    2*k-8≤T ∨ ∃ v∈W,∃ j≤3,h v+2+j=k ∧
      (∀ x∈U,h x=0→v∈nbr A x∩W) := by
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
    exact large_U_no_zero A W U h hU hUW hT hpos hl hUdeg hloc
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
  · left
    have h1:=hbud B hB; have h2:=hbud C hC
    exact two_disjoint_pairs_excess W B C h (hBW B hB) (hBW C hC) hdis hT (by have hh:=hmin B hB; omega) (by have hh:=hmin C hC; omega)
  · have hvW:v∈W:=by obtain ⟨B,hB⟩:=hP; exact hBW B hB (hv B hB)
    let j:=k-(h v+2)
    have hj:h v+2+j=k:=by dsimp [j]; have hh:=hhcap v hvW; omega
    by_cases hj3:j≤3
    · right
      exact ⟨v,hvW,j,hj3,hj,fun x hx hx0=>hv (N x) (mem_image_of_mem N (mem_filter.mpr ⟨hx,hx0⟩))⟩
    · left
      let F:=(P.biUnion id).erase v
      obtain ⟨hFne,hvF,hFimg,hFinj⟩:=pair_star_other_ends P v hP hcard hv
      have hFW:F⊆W:=by
        intro y hy
        obtain ⟨B,hB,hyB⟩:=mem_biUnion.mp (mem_erase.mp hy).2
        exact hBW B hB hyB
      have hμeq:∑ x∈F,μ ({v,x}:Finset (Fin n))=U0.card:=by
        rw [←hmu,←hFimg,sum_image (fun _ hx _ hy h=>hFinj hx hy h)]
      have hbound:∀ x∈F,j-3+μ ({v,x}:Finset (Fin n))≤h x:=by
        intro x hx
        have hB:({v,x}:Finset (Fin n))∈P:=by rw [←hFimg]; exact mem_image_of_mem _ hx
        have hh:=hbud _ hB
        have hne:v≠x:=fun he=>hvF (Eq.mp (congrArg (fun y:Fin n=>y∈F) he.symm) hx)
        rw [sum_pair hne] at hh
        omega
      have hhh:=common_hub_large_j_excess W U U0 F h v (fun x=>μ ({v,x}:Finset (Fin n))) hUW hU0 hU hT hpos hvW hFW hvF hFne hμeq (by omega) hj hbound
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
    exact triangle_excess W U U0 h hUW hU0 hU hT hpos hab hbc hac haW hbW hcW hμeq h1 h2 h3 hr
#print axioms large_U_small_hub_or_bound
end ShapeReduction
