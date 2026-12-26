import Rigidity1
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem rigidity_good_vertex (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (h:Fin n→ℕ) (x:Fin n) {k ex:ℕ}
    (hx:x∈W) (hxU:x∈U) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hQloop:¬Q x x) (hQdeg:(univ.filter (Q x)).card=k)
    (hQW:∀ y,Q x y→y∈W) (hQnear:∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ y∈W,(nbr A y∩W).card=h y+1+indicator (y∈U))
    (hex:(∑ y∈W,h y)≤2*ex) (hsmall:2*ex≤k-3) (hk:5≤k) :
    let N:=nbr A x∩W
    let R:=W\insert x N
    ∃ v∈N∩U,(nbr A v∩N)=∅ ∧ ∀ z∈nbr A v∩R,h z=0 := by
  let N:=nbr A x∩W
  let R:=W\insert x N
  let P:=N∩U
  let F:=fun y:Fin n=>nbr A y∩R
  let V:=R.filter (Q x)
  let μ:=(∑ y∈N,(F y).card)-V.card
  let m:=fun z:Fin n=>(N.filter (fun y=>z∈F y)).card
  have hh:=rigidity_local_slack A Q W U h x hx hxU hs hl hAQ hQloop hQdeg hQW hQnear hdeg hex hsmall hk
  change V⊆N.biUnion F ∧ (∑ y∈R,h y)+(∑ y∈N,(nbr A y∩N).card)+μ+1≤P.card at hh
  obtain ⟨hVsub,hslack⟩:=hh
  have hFsub:∀ y,F y⊆R:=fun y=>inter_subset_right
  have hsum:∑ y∈N,(F y).card=∑ z∈R,m z:=by
    have he:∀ y,(F y).card=∑ z∈R,indicator (z∈F y):=by
      intro y
      have hh:R.filter (fun z=>z∈F y)=F y:=by ext z; simp only [mem_filter]; exact ⟨fun h=>h.2,fun h=>⟨hFsub y h,h⟩⟩
      calc
        _=(R.filter (fun z=>z∈F y)).card:=by rw [hh]
        _=_:=by rw [card_filter]; rfl
    simp_rw [he]
    rw [sum_comm]
    apply sum_congr rfl; intro z hz
    dsimp [m]; rw [card_filter]; rfl
  have hm:∀ z∈R,indicator (Q x z)≤m z:=by
    intro z hz
    by_cases hq:Q x z
    · have hv:z∈V:=mem_filter.mpr ⟨hz,hq⟩
      obtain ⟨y,hy,hzy⟩:=mem_biUnion.mp (hVsub hv)
      have hpos:0<m z:=card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hzy⟩⟩
      simp [indicator,hq]; omega
    · simp [indicator,hq]
  have hV:V.card=∑ z∈R,indicator (Q x z):=by dsimp [V]; rw [card_filter]; rfl
  have hmu:μ=∑ z∈R,(m z-indicator (Q x z)):=by
    dsimp [μ]; rw [hsum,hV,←sum_tsub_distrib R hm]
  let Rhi:=R.filter (fun z=>1≤h z)
  have hhigh:∑ z∈Rhi,m z≤(∑ z∈R,h z)+μ:=by
    have h1:∀ z∈R,m z*(indicator (z∈Rhi))≤h z+(m z-indicator (Q x z)):=by
      intro z hz
      have hh:=hm z hz
      by_cases hz':z∈Rhi
      · have hhz:1≤h z:=(mem_filter.mp hz').2
        simp [indicator,hz']
        by_cases hq:Q x z <;> simp [hq,indicator] at hh ⊢
        omega
      · simp [indicator,hz']
    have hSum:=sum_le_sum h1
    rw [sum_add_distrib,←hmu] at hSum
    have he:∑ z∈R,m z*indicator (z∈Rhi)=∑ z∈Rhi,m z:=by
      have hh:R.filter (fun z=>z∈Rhi)=Rhi:=by ext z; simp [Rhi]
      rw [←hh,sum_filter]
      apply sum_congr rfl; intro z hz
      by_cases hz':z∈Rhi <;> simp [indicator,hz',hz]
    rwa [he] at hSum
  let B1:=P.filter (fun y=>(nbr A y∩N).Nonempty)
  let B2:=P.filter (fun y=>∃ z∈F y,1≤h z)
  have hB1:B1.card≤∑ y∈N,(nbr A y∩N).card:=by
    have hh:∀ y∈B1,1≤(nbr A y∩N).card:=fun y hy=>card_pos.mpr (mem_filter.mp hy).2
    have hsum1:=sum_le_sum hh
    rw [sum_const,nsmul_eq_mul,mul_one] at hsum1
    change B1.card≤∑ y∈B1,(nbr A y∩N).card at hsum1
    exact hsum1.trans (sum_le_sum_of_subset_of_nonneg (subset_trans (filter_subset _ _) inter_subset_left) (fun _ _ _=>Nat.zero_le _))
  have hB2:B2.card≤∑ z∈Rhi,m z:=by
    have hs':∀ y∈B2,1≤(F y∩Rhi).card:=by
      intro y hy
      obtain ⟨z,hz,hzH⟩:=(mem_filter.mp hy).2
      exact card_pos.mpr ⟨z,mem_inter.mpr ⟨hz,mem_filter.mpr ⟨hFsub y hz,hzH⟩⟩⟩
    have hsum2:=sum_le_sum hs'
    rw [sum_const,nsmul_eq_mul,mul_one] at hsum2
    change B2.card≤∑ y∈B2,(F y∩Rhi).card at hsum2
    have hB2sub:B2⊆N:=subset_trans (filter_subset _ _) inter_subset_left
    have hh:=sum_le_sum_of_subset_of_nonneg hB2sub (f:=fun y=>(F y∩Rhi).card) (fun _ _ _=>Nat.zero_le _)
    have he:∑ y∈N,(F y∩Rhi).card=∑ z∈Rhi,m z:=by
      have hloc:∀ y,(F y∩Rhi).card=∑ z∈Rhi,indicator (z∈F y):=by
        intro y
        have hh:Rhi.filter (fun z=>z∈F y)=F y∩Rhi:=by ext z; simp [and_comm]
        calc
          _=(Rhi.filter (fun z=>z∈F y)).card:=by rw [hh]
          _=_:=by rw [card_filter]; rfl
      simp_rw [hloc]; rw [sum_comm]
      apply sum_congr rfl; intro z hz
      dsimp [m]; rw [card_filter]; rfl
    rw [he] at hh
    exact hsum2.trans hh
  have hB:=card_union_le (s:=B1) (t:=B2)
  have hlt:(B1∪B2).card<P.card:=by omega
  have hPne:(P\(B1∪B2)).Nonempty:=by
    apply card_pos.mp
    rw [card_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))]
    change 0<P.card-(B1∪B2).card
    omega
  obtain ⟨v,hv⟩:=hPne
  obtain ⟨hvP,hvB⟩:=mem_sdiff.mp hv
  have hvB1:v∉B1:=fun h=>hvB (mem_union_left _ h)
  have hvB2:v∉B2:=fun h=>hvB (mem_union_right _ h)
  refine ⟨v,hvP,?_,?_⟩
  · apply not_nonempty_iff_eq_empty.mp
    intro hh; exact hvB1 (mem_filter.mpr ⟨hvP,hh⟩)
  · intro z hz
    by_contra! hh
    exact hvB2 (mem_filter.mpr ⟨hvP,z,hz,by omega⟩)
#print axioms rigidity_good_vertex
end ShapeReduction
