import ShapeAMono
open Finset Classical GraphClassRows WindowStructure
namespace ShapeANoHub
variable {n:ℕ}
theorem component_partner_budget (A:Fin n→Fin n→Bool)
    (W U C:Finset (Fin n)) (h:Fin n→ℕ) (x:Fin n) {k:ℕ}
    (hCW:C⊆W) (hx:x∈C) (hxU:x∈U)
    (hl:∀ v,A v v=false)
    (hdeg:∀ v∈W,(nbr A v∩W).card=h v+(if v∈U then 2 else 1))
    (hclosed:∀ v∈C,∀ y∈W,A v y=true→y∈C)
    (hneed:k≤∑ v∈nbr A x∩W,(nbr A v∩W).card) :
    k+1≤(∑ v∈C,h v)+(C∩U).card+2 := by
  let N:=nbr A x∩W
  have hN:N⊆C.erase x:=by
    intro v hv
    have hA:A x v=true:=by simpa [nbr] using (mem_inter.mp hv).1
    have hvC:=hclosed x hx v (mem_inter.mp hv).2 hA
    have hne:v≠x:=by intro he; subst v; rw [hl] at hA; contradiction
    exact mem_erase.mpr ⟨hne,hvC⟩
  have hdef:∀ v∈N,(nbr A v∩W).card=h v+1+indicator (v∈U):=by
    intro v hv
    rw [hdeg v (mem_inter.mp hv).2]
    by_cases hh:v∈U <;> simp [hh,indicator]
  change k≤∑ v∈N,(nbr A v∩W).card at hneed
  rw [sum_congr rfl hdef,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hneed
  have hnx:N.card=h x+2:=by dsimp [N]; rw [hdeg x (hCW hx)]; simp [hxU]
  rw [hnx] at hneed
  change k≤(∑ v∈N,h v)+(h x+2)+(∑ v∈N,indicator (v∈U)) at hneed
  have hsum:∑ v∈N,h v≤∑ v∈C.erase x,h v:=sum_le_sum_of_subset_of_nonneg hN (fun _ _ _=>Nat.zero_le _)
  have hsum2: (∑ v∈C.erase x,h v)+h x=∑ v∈C,h v:=sum_erase_add _ _ hx
  have hNu: N.filter (fun v=>v∈U)⊆(C∩U).erase x:=by
    intro v hv
    obtain ⟨hvN,hvU⟩:=mem_filter.mp hv
    obtain ⟨hne,hvC⟩:=mem_erase.mp (hN hvN)
    exact mem_erase.mpr ⟨hne,mem_inter.mpr ⟨hvC,hvU⟩⟩
  have hcu: x∈C∩U:=mem_inter.mpr ⟨hx,hxU⟩
  have hcard:=card_le_card hNu
  rw [card_erase_of_mem hcu,card_filter] at hcard
  change (∑ v∈N,indicator (v∈U))≤(C∩U).card-1 at hcard
  have hpos:=card_pos.mpr ⟨x,hcu⟩
  omega
#print axioms component_partner_budget

theorem two_components_cost (W U C D:Finset (Fin n)) (h:Fin n→ℕ) {k ρ A T w:ℕ}
    (hCW:C⊆W) (hDW:D⊆W) (hCD:Disjoint C D)
    (_hUW:U⊆W) (hU:U.card=ρ) (hρ:ρ≤k) (hW:W.card=A+ρ)
    (hT:T=∑ v∈W,h v) (hw:2*w=A+T)
    (hC:k+1≤C.card) (hD:k+1≤D.card)
    (hc:k+1≤(∑ v∈C,h v)+(C∩U).card+2)
    (hd:k+1≤(∑ v∈D,h v)+(D∩U).card+2) :
    k≤w := by
  have hW':C∪D⊆W:=union_subset hCW hDW
  have hcard:=card_le_card hW'
  rw [card_union_of_disjoint hCD,hW] at hcard
  have hsum:=sum_le_sum_of_subset_of_nonneg hW' (f:=h) (fun _ _ _=>Nat.zero_le _)
  rw [sum_union hCD,←hT] at hsum
  have hdis:Disjoint (C∩U) (D∩U):=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hCD (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have hUC:(C∩U)∪(D∩U)⊆U:=union_subset inter_subset_right inter_subset_right
  have huc:=card_le_card hUC
  rw [card_union_of_disjoint hdis,hU] at huc
  omega
#print axioms two_components_cost
theorem one_K_from_budget
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) (W U:Finset (Fin n))
    (b:Fin n) (h:Fin n→ℕ) {k ρ a T w:ℕ}
    (hb:b∉W) (hUW:U⊆W) (hU:U.card=ρ) (hρ:1≤ρ) (hρk:ρ≤k)
    (hW:W.card=a+ρ) (hT:T=∑ v∈W,h v) (hw:2*w=a+T)
    (hcheap:w<k)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQloop:∀ x,¬Q x x) (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQW:∀ x∈U,∀ y,Q x y→y∈W)
    (hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ v∈W,(nbr A v∩W).card=h v+(if v∈U then 2 else 1))
    (hneed:∀ x∈U,k≤∑ v∈nbr A x∩W,(nbr A v∩W).card) :
    ∃ q∈roots (inducedAdj A W) b W,U⊆comp (inducedAdj A W) b q := by
  let R:=roots (inducedAdj A W) b W
  let C:=comp (inducedAdj A W) b
  have hpart:=centre_component_partition (W:=W) (z:=b) hs
  change R.biUnion C=W.erase b ∧ (↑R:Set (Fin n)).PairwiseDisjoint C at hpart
  rw [erase_eq_of_notMem hb] at hpart
  have hCW:∀ q∈R,C q⊆W:=fun q hq=>subset_trans (inducedComp_subset (mem_erase.mp (mem_filter.mp hq).1).2) (erase_subset _ _)
  have hclosed:∀ q∈R,∀ v∈C q,∀ y∈W,A v y=true→y∈C q:=by
    intro q hq v hv y hy hA
    exact generic_near_component hb (mem_erase.mp (mem_filter.mp hq).1).2 hv hy (Or.inr (Or.inl hA))
  have hlarge:∀ q∈R,∀ x∈C q,x∈U→k+1≤(C q).card:=by
    intro q hq x hx hxU
    have hsub:insert x (univ.filter (Q x))⊆C q:=by
      intro y hy
      rcases mem_insert.mp hy with he|hy
      · exact he ▸ hx
      · have hQ:Q x y:=(mem_filter.mp hy).2
        exact generic_near_component hb (mem_erase.mp (mem_filter.mp hq).1).2 hx (hQW x hxU y hQ) (hQnear x hxU y hQ)
    have hc:=card_le_card hsub
    rw [card_insert_of_notMem (by simp [hQloop]),hQdeg] at hc
    omega
  have hUn:U.Nonempty:=card_pos.mp (by omega)
  obtain ⟨x,hx⟩:=hUn
  have hxR:x∈R.biUnion C:=by rw [hpart.1]; exact hUW hx
  obtain ⟨q,hq,hxC⟩:=mem_biUnion.mp hxR
  refine ⟨q,hq,?_⟩
  intro y hy
  by_contra hyC
  have hyR:y∈R.biUnion C:=by rw [hpart.1]; exact hUW hy
  obtain ⟨q',hq',hyC'⟩:=mem_biUnion.mp hyR
  have hneq:q≠q':=fun he=>hyC (he ▸ hyC')
  have h1:=component_partner_budget A W U (C q) h x (hCW q hq) hxC hx hl hdeg (hclosed q hq) (hneed x hx)
  have h2:=component_partner_budget A W U (C q') h y (hCW q' hq') hyC' hy hl hdeg (hclosed q' hq') (hneed y hy)
  have hh:=two_components_cost W U (C q) (C q') h (hCW q hq) (hCW q' hq') (hpart.2 hq hq' hneq) hUW hU hρk hW hT hw (hlarge q hq x hxC hx) (hlarge q' hq' y hyC' hy) h1 h2
  omega
#print axioms one_K_from_budget
theorem U_partner_near {I:Type*} [DecidableEq I]
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (col:Fin n→Option I) (E:I→Finset (Fin n))
    (hUW:U⊆W) (hUcol:∀ x∈U,col x=none)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hEcover:∀ y∉W,∃ i,y∈E i)
    (hQext:∀ v∈W,∀ i,∀ y∈E i,Q v y↔col v=some i) :
    (∀ x∈U,∀ y,Q x y→y∈W) ∧
    (∀ x∈U,∀ y,Q x y→stripNear A W x y) := by
  have hQW:∀ x∈U,∀ y,Q x y→y∈W:=by
    intro x hx y hq
    by_contra hy
    obtain ⟨i,hi⟩:=hEcover y hy
    have hh:col x=some i:=(hQext x (hUW hx) i y hi).mp hq
    rw [hUcol x hx] at hh
    contradiction
  refine ⟨hQW,?_⟩
  intro x hx y hq
  rcases hcover x y hq with he|he|⟨z,_,hxz,hzy⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr ⟨z,hQW x hx z (hAQ x z hxz),hxz,hzy⟩)
#print axioms U_partner_near

theorem W_neighbour_sum (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W:Finset (Fin n)) (x:Fin n) {k:ℕ}
    (hx:x∈W) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQloop:¬Q x x) (hQdeg:(univ.filter (Q x)).card=k)
    (hQW:∀ y,Q x y→y∈W)
    (hQnear:∀ y,Q x y→stripNear A W x y) :
    k≤∑ z∈nbr A x∩W,(nbr A z∩W).card := by
  let N:=nbr A x∩W
  let F:=fun z:Fin n=>insert z ((nbr A z∩W).erase x)
  have hCover:univ.filter (Q x)⊆N.biUnion F:=by
    intro y hy
    have hq:Q x y:=(mem_filter.mp hy).2
    have hyW:=hQW y hq
    have hyne:y≠x:=fun he=>hQloop (he ▸ hq)
    rcases hQnear y hq with he|he|⟨z,hzW,hxz,hzy⟩
    · exact (hyne he.symm).elim
    · have hyN:y∈N:=by simp [N,nbr,he,hyW]
      exact mem_biUnion.mpr ⟨y,hyN,mem_insert_self _ _⟩
    · have hzN:z∈N:=by simp [N,nbr,hxz,hzW]
      have hyF:y∈F z:=mem_insert_of_mem (mem_erase.mpr ⟨hyne,by simp [nbr,hzy,hyW]⟩)
      exact mem_biUnion.mpr ⟨z,hzN,hyF⟩
  have hcardF:∀ z∈N,(F z).card=(nbr A z∩W).card:=by
    intro z hz
    have hAxz:A x z=true:=by simpa [nbr] using (mem_inter.mp hz).1
    have hxZ:x∈nbr A z∩W:=by simp [nbr,hs z x,hAxz,hx]
    have hzn:z∉(nbr A z∩W).erase x:=by simp [nbr,hl]
    dsimp [F]
    rw [card_insert_of_notMem hzn,card_erase_of_mem hxZ]
    have hh:=card_pos.mpr ⟨x,hxZ⟩
    omega
  have hc:=card_le_card hCover
  rw [hQdeg] at hc
  have hsum:=card_biUnion_le (s:=N) (t:=F)
  rw [sum_congr rfl hcardF] at hsum
  exact hc.trans hsum
#print axioms W_neighbour_sum
theorem shapeA_one_K {I:Type*} [DecidableEq I]
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (b:Fin n) (col:Fin n→Option I) (E:I→Finset (Fin n))
    (h:Fin n→ℕ) {k ρ a T w:ℕ}
    (hb:b∉W) (hUW:U⊆W) (hU:U.card=ρ) (hρ:1≤ρ) (hρk:ρ≤k)
    (hW:W.card=a+ρ) (hT:T=∑ v∈W,h v) (hw:2*w=a+T)
    (hcheap:w<k)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQloop:∀ x,¬Q x x) (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hUcol:∀ x∈U,col x=none)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hEcover:∀ y∉W,∃ i,y∈E i)
    (hQext:∀ v∈W,∀ i,∀ y∈E i,Q v y↔col v=some i)
    (hdeg:∀ v∈W,(nbr A v∩W).card=h v+(if v∈U then 2 else 1)) :
    ∃ q∈roots (inducedAdj A W) b W,U⊆comp (inducedAdj A W) b q := by
  obtain ⟨hQW,hQnear⟩:=U_partner_near A Q W U col E hUW hUcol hAQ hcover hEcover hQext
  exact one_K_from_budget A Q W U b h hb hUW hU hρ hρk hW hT hw hcheap hs hl hQloop hQdeg hQW hQnear hdeg
    (fun x hx=>W_neighbour_sum A Q W x (hUW hx) hs hl (hQloop x) (hQdeg x) (hQW x hx) (hQnear x hx))
#print axioms shapeA_one_K
end ShapeANoHub
