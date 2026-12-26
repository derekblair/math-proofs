import OneLarge
import TwoLarge
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem ordered_pair_endpoints {V:Type*} [DecidableEq V] (P:Finset V) (h:V→ℕ)
    (hp:P.card=2) : ∃ a b,a≠b ∧ P={a,b} ∧ h b≤h a := by
  obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp hp
  by_cases he:h b≤h a
  · exact ⟨a,b,hab,rfl,he⟩
  · exact ⟨b,a,hab.symm,pair_comm _ _,by omega⟩
theorem window_no_full_degree_sharp (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k r:ℕ}
    (hk:5≤k) (hr:3≤r) (hrk:k-4≤r) (hn:n=k+1+r) (hn11:11≤n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (hdeg:∀ x,GraphClassRows.d A x<k) :
    2*k-6≤2*((edgeSet A).card-n) := by
  by_contra! hfail
  obtain ⟨x,y,hx,hy,hdis⟩:=(actual_window_sharp_or_disjoint A Q hk hr hrk hn hs hl hAQ hQsym hQdeg hQloop hcover hconn hdeg).resolve_left (by omega)
  let h:=fun v=>GraphClassRows.d A v-2
  obtain ⟨hB,hD,hzero,heq⟩:=window_disjoint_equality_localize A Q hk (by omega) hs hl hAQ hQsym hQdeg hQloop hcover hconn hdeg (by omega) x y hx hy hdis
  change (∑ v∈nbr A x,h v)=k-4 at hB
  change (∑ v∈nbr A y,h v)=k-4 at hD
  change ∀ v∉nbr A x∪nbr A y,h v=0 at hzero
  have hxcard:(nbr A x).card=2:=by rw [nbr_card,hx]
  have hycard:(nbr A y).card=2:=by rw [nbr_card,hy]
  obtain ⟨a,b,hab,hpair,hord⟩:=ordered_pair_endpoints (nbr A x) h hxcard
  obtain ⟨c,d,hcd,hpair',hord'⟩:=ordered_pair_endpoints (nbr A y) h hycard
  rw [hpair,hpair'] at hdis
  have hac:a≠c:=fun he=>Finset.disjoint_left.mp hdis (by simp : a∈({a,b}:Finset (Fin n))) (by simp [he])
  have had:a≠d:=fun he=>Finset.disjoint_left.mp hdis (by simp : a∈({a,b}:Finset (Fin n))) (by simp [he])
  have hbc:b≠c:=fun he=>Finset.disjoint_left.mp hdis (by simp : b∈({a,b}:Finset (Fin n))) (by simp [he])
  have hbd:b≠d:=fun he=>Finset.disjoint_left.mp hdis (by simp : b∈({a,b}:Finset (Fin n))) (by simp [he])
  rw [hpair,sum_pair hab] at hB
  rw [hpair',sum_pair hcd] at hD
  have ha:1≤h a:=by omega
  have hc:1≤h c:=by omega
  have hF:∀ v∉({a,b,c,d}:Finset (Fin n)),h v=0:=by
    intro v hv
    apply hzero v
    rw [hpair,hpair']
    have hv':v≠a∧v≠b∧v≠c∧v≠d:=by simpa using hv
    simp [hv'.1,hv'.2.1,hv'.2.2.1,hv'.2.2.2]
  have hS:supportSet A=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hh
    exact (Nat.ne_of_lt (hdeg s)) (support_saturation A Q hs hl hAQ hQdeg hQloop hcover hh).2
  have hL:leafSet A=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl'
    obtain ⟨u,hu⟩:=leaf_unique A hl'
    have hh:u∈supportSet A:=mem_filter.mpr ⟨mem_univ _,l,hl',(hu u).mpr rfl⟩
    simp [hS] at hh
  have hC:coreSet A=univ:=by simp [coreSet,hL]
  have hmin:∀ v,2≤GraphClassRows.d A v:=by
    intro v
    have hh:=core_minimum_degree A Q (by omega :2≤k) (by omega :k+1<n) hs hl hAQ hQsym hQdeg hQloop hcover hconn v (by rw [hC]; simp)
    simpa [hC,nbr_card] using hh
  by_cases hb0:h b=0 <;> by_cases hd0:h d=0
  · have hz:∀ v∉({a,c}:Finset (Fin n)),h v=0:=by
      intro v hv
      by_cases hvb:v=b
      · simpa [hvb] using hb0
      by_cases hvd:v=d
      · simpa [hvd] using hd0
      have hv':v≠a∧v≠c:=by simpa using hv
      exact hF v (by simp [hv'.1,hv'.2,hvb,hvd])
    exact two_large_endpoints_impossible A Q hk (by omega) hs hl hAQ hQsym hQdeg hQloop hcover hmin a c hac h (fun _=>rfl) (by omega) (by omega) hz
  · have hz:∀ v∉({a,c,d}:Finset (Fin n)),h v=0:=by
      intro v hv
      by_cases hvb:v=b
      · simpa [hvb] using hb0
      have hv':v≠a∧v≠c∧v≠d:=by simpa using hv
      exact hF v (by simp [hv'.1,hv'.2.1,hv'.2.2,hvb])
    exact one_large_endpoint_impossible A Q hk (by omega) hs hl hQdeg hQloop hcover hmin a c d hac had hcd h (fun _=>rfl) (by omega) hc (by omega) hD hz
  · have hz:∀ v∉({c,a,b}:Finset (Fin n)),h v=0:=by
      intro v hv
      by_cases hvd:v=d
      · simpa [hvd] using hd0
      have hv':v≠c∧v≠a∧v≠b:=by simpa using hv
      exact hF v (by simp [hv'.1,hv'.2.1,hv'.2.2,hvd])
    exact one_large_endpoint_impossible A Q hk (by omega) hs hl hQdeg hQloop hcover hmin c a b hac.symm hbc.symm hab h (fun _=>rfl) (by omega) ha (by omega) hB hz
  · exact four_positive_actual_impossible A Q hk (by omega) hn11 hs hl hQdeg hQloop hcover hmin a b c d hab hac had hbc hbd hcd h (fun _=>rfl) ha (by omega) hc (by omega) hB hD hF
#print axioms window_no_full_degree_sharp
end ShapeReduction
