import FourBudget
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem window_disjoint_equality_localize (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:5≤k) (hn:k+1<n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (hdeg:∀ x,GraphClassRows.d A x<k)
    (hsmall:2*((edgeSet A).card-n)≤2*k-8)
    (x y:Fin n) (hx:GraphClassRows.d A x=2) (hy:GraphClassRows.d A y=2)
    (hdis:Disjoint (nbr A x) (nbr A y)) :
    let h:=fun v=>GraphClassRows.d A v-2
    (∑ v∈nbr A x,h v)=k-4 ∧ (∑ v∈nbr A y,h v)=k-4 ∧
      (∀ v∉nbr A x∪nbr A y,h v=0) ∧ 2*((edgeSet A).card-n)=2*k-8 := by
  let h:=fun v=>GraphClassRows.d A v-2
  have hS:supportSet A=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hh
    exact (Nat.ne_of_lt (hdeg s)) (support_saturation A Q hs hl hAQ hQdeg hQloop hcover hh).2
  have hL:leafSet A=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl'
    obtain ⟨z,hz⟩:=leaf_unique A hl'
    have hh:z∈supportSet A:=mem_filter.mpr ⟨mem_univ _,l,hl',(hz z).mpr rfl⟩
    simp [hS] at hh
  have hC:coreSet A=univ:=by simp [coreSet,hL]
  have hmin:∀ v,2≤GraphClassRows.d A v:=by
    intro v
    have hh:=core_minimum_degree A Q (by omega :2≤k) hn hs hl hAQ hQsym hQdeg hQloop hcover hconn v (by rw [hC]; simp)
    simpa [hC,nbr_card] using hh
  have hT:2*((edgeSet A).card-n)=∑ v,h v:=by
    have hh:=(core_degree_excess A Q (by omega :2≤k) hn hs hl hAQ hQsym hQdeg hQloop hcover hconn).2
    simpa [hC,h,nbr_card] using hh
  have hUdeg:∀ v:Fin n,(nbr A v∩univ).card=h v+2:=by
    intro v
    rw [inter_univ,nbr_card]
    have hm:=hmin v
    dsimp [h]
    omega
  have hdu:∀ v∈(univ:Finset (Fin n)),(nbr A v∩univ).card≤h v+1+indicator (v∈(univ:Finset (Fin n))):=by
    intro v hv
    have hh:=hUdeg v
    simp [indicator] at *
    omega
  have hloc:∀ v:Fin n,k≤(∑ z∈nbr A v,h z)+2*h v+4:=by
    intro v
    have hh:=U_local_excess A Q univ univ h v (mem_univ _) (mem_univ _) hs hl (hQloop v) (hQdeg v)
      (fun _ _=>mem_univ _) (hcover v) hdu (hUdeg v)
    simpa using hh
  have h1:=hloc x
  have h2:=hloc y
  have hx0:h x=0:=by simp [h,hx]
  have hy0:h y=0:=by simp [h,hy]
  rw [hx0] at h1
  rw [hy0] at h2
  let F:=nbr A x∪nbr A y
  have hsum:=sum_le_sum_of_subset_of_nonneg (subset_univ F) (f:=h) (fun _ _ _=>Nat.zero_le _)
  change (∑ v∈nbr A x∪nbr A y,h v)≤∑ v,h v at hsum
  rw [sum_union hdis,←hT] at hsum
  have heq:2*((edgeSet A).card-n)=2*k-8:=by omega
  have hB:(∑ v∈nbr A x,h v)=k-4:=by omega
  have hD:(∑ v∈nbr A y,h v)=k-4:=by omega
  have hzero:∀ v∉F,h v=0:=by
    intro v hv
    have hh:=sum_le_sum_of_subset_of_nonneg (subset_univ (insert v F)) (f:=h) (fun _ _ _=>Nat.zero_le _)
    rw [sum_insert hv,show F=nbr A x∪nbr A y from rfl,sum_union hdis,hB,hD,←hT,heq] at hh
    omega
  exact ⟨hB,hD,hzero,heq⟩
#print axioms window_disjoint_equality_localize
end ShapeReduction
