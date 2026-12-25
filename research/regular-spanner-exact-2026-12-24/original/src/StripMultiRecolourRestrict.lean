import StripMultiRecolourAll
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem stripNear_component_restrict {A:Fin n→Fin n→Bool} {W U:Finset (Fin n)} {v u:Fin n}
    (hU:U⊆W) (hv:v∈U) (_hu:u∈U)
    (hclosed:∀ x∈U,∀ y∈W,stripNear A W x y→y∈U) :
    stripNear A U v u↔stripNear A W v u := by
  constructor
  · intro h
    rcases h with h|h|⟨z,hz,hvz,hzu⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨z,hU hz,hvz,hzu⟩)
  · intro h
    rcases h with h|h|⟨z,hz,hvz,hzu⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨z,hclosed v hv z hz (Or.inr (Or.inl hvz)),hvz,hzu⟩)
theorem strip_weight_restrict {A:Fin n→Fin n→Bool} {W U B:Finset (Fin n)}
    {P:Fin n→Fin n→Prop} {v:Fin n}
    (hU:U⊆W) (hB:B⊆W) (hv:v∈U)
    (hclosed:∀ x∈U,∀ y∈W,stripNear A W x y→y∈U)
    (hP:∀ y∈W,P v y→y∈U) :
    ((nearOpposite A U (if v∈B∩U then U\(B∩U) else B∩U) v).card:ℤ)-(U.filter (P v)).card =
      ((nearOpposite A W (if v∈B then W\B else B) v).card:ℤ)-(W.filter (P v)).card := by
  have hpEq:U.filter (P v)=W.filter (P v) := by
    ext u; simp only [mem_filter]
    exact ⟨fun h=>⟨hU h.1,h.2⟩,fun h=>⟨hP u h.1 h.2,h.2⟩⟩
  have hnEq : nearOpposite A U (if v∈B∩U then U\(B∩U) else B∩U) v =
      nearOpposite A W (if v∈B then W\B else B) v := by
    ext u
    by_cases hvB:v∈B
    · simp only [nearOpposite,mem_inter,hvB,hv,and_true,ite_true,mem_filter,mem_sdiff]
      constructor
      · rintro ⟨⟨hu,hnb⟩,hn⟩
        exact ⟨⟨hU hu,fun hh=>hnb ⟨hh,hu⟩⟩,(stripNear_component_restrict hU hv hu hclosed).mp hn⟩
      · rintro ⟨⟨hu,hnB⟩,hn⟩
        have huU:=hclosed v hv u hu hn
        exact ⟨⟨huU,fun hh=>hnB hh.1⟩,(stripNear_component_restrict hU hv huU hclosed).mpr hn⟩
    · simp only [nearOpposite,mem_inter,hvB,false_and,ite_false,mem_filter]
      constructor
      · rintro ⟨⟨huB,huU⟩,hn⟩
        exact ⟨huB,(stripNear_component_restrict hU hv huU hclosed).mp hn⟩
      · rintro ⟨huB,hn⟩
        have huU:=hclosed v hv u (hB huB) hn
        exact ⟨⟨huB,huU⟩,(stripNear_component_restrict hU hv huU hclosed).mpr hn⟩
  rw [hnEq,hpEq]
#print axioms stripNear_component_restrict
#print axioms strip_weight_restrict
theorem strip_reach_restrict {A:Fin n→Fin n→Bool} {W U:Finset (Fin n)} {v u:Fin n}
    (hv:v∈U) (hclosed:∀ x∈U,∀ y∈W,stripNear A W x y→y∈U)
    (hR:ReachWithin A W v u) : ReachWithin A U v u := by
  have h : u∈U ∧ ReachWithin A U v u := by
    unfold ReachWithin at hR ⊢
    induction hR with
    | refl => exact ⟨hv,Relation.ReflTransGen.refl⟩
    | @tail x y hxy hstep ih =>
      obtain ⟨hx,hy,hA⟩:=hstep
      have hyU:=hclosed x ih.1 y hy (Or.inr (Or.inl hA))
      exact ⟨hyU,ih.2.tail ⟨ih.1,hyU,hA⟩⟩
  exact h.2
#print axioms strip_reach_restrict

theorem strip_mixed_restrict_no {K:Type*} [DecidableEq K]
    {A:Fin n→Fin n→Bool} {W B:Finset (Fin n)} {b:Fin n}
    (L:Fin n→K) (P:Fin n→Fin n→Prop) {p r:ℕ}
    (hp:3≤p) (hr:p≤r) (hr':r≤2*p-3)
    (hb:b∉W) (hB:B⊆W) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hsP:∀ x∈W,∀ y∈W,P x y↔P y x) (hlP:∀ x∈W,¬P x x)
    (hdP:∀ x∈W,∀ y∈W,P x y→A x y=false)
    (hcross:∀ x∈W,∀ y∈W,((x∈B ∧ y∉B)∨(y∈B ∧ x∉B))→P x y→stripNear A W x y)
    (hnear:∀ x∈W,∀ y∈W,stripNear A W x y→L x=L y)
    (hReach:∀ x∈W,∀ y∈W,L x=L y→ReachWithin A W x y)
    (hPkeep:∀ x∈W,∀ y∈W,P x y→
      (∃ z∈B,L z=L x)→(∃ z∈W\B,L z=L x)→
      (∃ z∈B,L z=L y)∧(∃ z∈W\B,L z=L y))
    (he:(insideEdges A W).card+2≤2*p+r+HubEndpointCheck.strip p (2*p+r))
    (hc:∀ v∈W,((nearOpposite A W (if v∈B then W\B else B) v).card:ℤ)-(W.filter (P v)).card≤p)
    (hd:((p*(2*p+r):ℕ):ℤ)≤∑ v∈W,(((nearOpposite A W (if v∈B then W\B else B) v).card:ℤ)-(W.filter (P v)).card)) : False := by
  classical
  let mixed:=fun k=>(∃ z∈B,L z=k)∧(∃ z∈W\B,L z=k)
  let U:=W.filter (fun v=>mixed (L v))
  let X:=B∩U
  let w:=fun v=>((nearOpposite A W (if v∈B then W\B else B) v).card:ℤ)-(W.filter (P v)).card
  have hU:U⊆W:=filter_subset _ _
  have hX:X⊆U:=inter_subset_right
  have hclosed:∀ x∈U,∀ y∈W,stripNear A W x y→y∈U := by
    intro x hx y hy hn
    obtain ⟨hxW,hxm⟩:=mem_filter.mp hx
    exact mem_filter.mpr ⟨hy,by rw [←hnear x hxW y hy hn]; exact hxm⟩
  have hEq:∀ v∈U,((nearOpposite A U (if v∈X then U\X else X) v).card:ℤ)-(U.filter (P v)).card=w v := by
    intro v hv
    obtain ⟨hvW,hvm⟩:=mem_filter.mp hv
    exact strip_weight_restrict hU hB hv hclosed (fun y hy hpy=>mem_filter.mpr ⟨hy,hPkeep v hvW y hy hpy hvm.1 hvm.2⟩)
  have hnon:∀ v∈W\U,w v≤0 := by
    intro v hv
    obtain ⟨hvW,hvU⟩:=mem_sdiff.mp hv
    have hnm:¬mixed (L v):=fun h=>hvU (mem_filter.mpr ⟨hvW,h⟩)
    have hn:nearOpposite A W (if v∈B then W\B else B) v=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨huC,hnu⟩:=mem_filter.mp hu
      by_cases hvB:v∈B
      · rw [ite_eq_left hvB] at huC
        exact hnm ⟨⟨v,hvB,rfl⟩,⟨u,huC,(hnear v hvW u (mem_sdiff.mp huC).1 hnu).symm⟩⟩
      · rw [ite_eq_right hvB] at huC
        exact hnm ⟨⟨u,huC,(hnear v hvW u (hB huC) hnu).symm⟩,⟨v,mem_sdiff.mpr ⟨hvW,hvB⟩,rfl⟩⟩
    change ((nearOpposite A W (if v∈B then W\B else B) v).card:ℤ)-(W.filter (P v)).card≤0
    rw [hn]; simp
  have hsum:=sum_sdiff hU (f:=w)
  have hneg:=sum_nonpos hnon
  have hdU:((p*(2*p+r):ℕ):ℤ)≤∑ v∈U,w v := by change ((p*(2*p+r):ℕ):ℤ)≤∑ v∈W,w v at hd; linarith only [hd,hsum,hneg]
  have hEdge:insideEdges A U⊆insideEdges A W := by
    intro e he
    obtain ⟨hE,h1,h2⟩:=mem_filter.mp he
    exact mem_filter.mpr ⟨hE,hU h1,hU h2⟩
  have hE:=card_le_card hEdge
  apply generic_strip_allowed_no (W:=U) (X:=X) (b:=b) (P:=P) hp hr hr' (fun h=>hb (hU h)) hX hs hl
  · intro x hx y hy; exact hsP x (hU hx) y (hU hy)
  · intro x hx; exact hlP x (hU hx)
  · intro x hx y hy; exact hdP x (hU hx) y (hU hy)
  · intro x hx y hy hc' hP'
    have hcross' : (x∈B∧y∉B)∨(y∈B∧x∉B) := by
      rcases hc' with ⟨hxX,hyX⟩|⟨hyX,hxX⟩
      · exact Or.inl ⟨(mem_inter.mp hxX).1,fun h=>hyX (mem_inter.mpr ⟨h,hy⟩)⟩
      · exact Or.inr ⟨(mem_inter.mp hyX).1,fun h=>hxX (mem_inter.mpr ⟨h,hx⟩)⟩
    exact (stripNear_component_restrict hU hx hy hclosed).mpr (hcross x (hU hx) y (hU hy) hcross' hP')
  · intro v hv
    obtain ⟨hvW,⟨x,hxB,hxL⟩,y,hyD,hyL⟩:=mem_filter.mp hv
    have hxU:x∈U:=mem_filter.mpr ⟨hB hxB,by rw [hxL]; exact (mem_filter.mp hv).2⟩
    have hyU:y∈U:=mem_filter.mpr ⟨(mem_sdiff.mp hyD).1,by rw [hyL]; exact (mem_filter.mp hv).2⟩
    exact ⟨⟨x,mem_inter.mpr ⟨hxB,hxU⟩,strip_reach_restrict hv hclosed (hReach v hvW x (hB hxB) hxL.symm)⟩,
      ⟨y,mem_sdiff.mpr ⟨hyU,fun h=>(mem_sdiff.mp hyD).2 (mem_inter.mp h).1⟩,strip_reach_restrict hv hclosed (hReach v hvW y (mem_sdiff.mp hyD).1 hyL.symm)⟩⟩
  · omega
  · intro v hv; rw [hEq v hv]; exact hc v (hU hv)
  · exact hdU.trans (by apply le_of_eq; apply sum_congr rfl; intro v hv; exact (hEq v hv).symm)
#print axioms strip_mixed_restrict_no
end WindowStructure
