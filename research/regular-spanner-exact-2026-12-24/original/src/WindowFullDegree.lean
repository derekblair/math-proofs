import WindowSharpFinal
open Finset Classical GraphClassRows WindowStructure
namespace HubEndpointCheck
theorem sFor_le_dminus3_large_p {d p:ℕ} (hd:4≤d) (hp:6≤p) (hpd:p≤d) (hpar:(d*p)%2=0) :
    sFor d p≤d-3 := by
  by_cases hsmall:d≤9
  · interval_cases d <;> interval_cases p <;> first | contradiction | decide +kernel
  · have hd10:10≤d:=by omega
    let j:=d+1-p
    let q:=j/(2*p)
    let b:=strip p j
    have hsum:p+j=d+1:=by dsimp [j]; omega
    have hj:j+1≤d-2:=by omega
    have hform:sFor d p=max (cr (2*p*j)) (j+1-q)+b-1:=rfl
    by_cases hb:b=0
    · have hcr:cr (2*p*j)≤d-2:=by
        apply (cr_le_iff _ _).2
        have hpi:(p:ℤ)+(j:ℤ)=(d:ℤ)+1:=by exact_mod_cast hsum
        have hdi:(10:ℤ)≤d:=by exact_mod_cast hd10
        have h:2*(p:ℤ)*j≤((d:ℤ)-2)*((d:ℤ)-2):=by
          nlinarith [sq_nonneg ((p:ℤ)-j),mul_nonneg (show 0≤(d:ℤ)-10 by linarith) (show 0≤(d:ℤ) by positivity)]
        exact_mod_cast (show (2*(p:ℤ)*j)≤((d-2:ℕ):ℤ)*((d-2:ℕ):ℤ) from by push_cast [Nat.cast_sub (show 2≤d by omega)]; exact h)
      have hM':j+1-q≤d-2:=(Nat.sub_le _ _).trans hj
      have hM:max (cr (2*p*j)) (j+1-q)≤d-2:=max_le hcr hM'
      rw [hform,hb,Nat.add_zero]
      exact (Nat.sub_le_sub_right hM 1).trans (by omega)
    · have hbpos:0<b:=Nat.pos_of_ne_zero hb
      obtain ⟨hp3,hj3,hj4,hqe⟩:=strip_pos_spec hbpos
      have hbB:b≤p/6+1:=strip_bound_nat p j
      have hcr:cr (2*p*j)≤j+1-q:=by
        apply (cr_le_iff _ _).2
        have hqe':q=1:=hqe
        rw [hqe',Nat.add_sub_cancel]
        exact Nat.mul_le_mul_right j (by omega : 2*p≤j)
      rw [hform,max_eq_right hcr]
      omega
#print axioms sFor_le_dminus3_large_p
end HubEndpointCheck

open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem connected_cheap_window_implies_full_degree (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {d p:ℕ}
    (hd:4≤d) (hp:2≤p) (hpd:p≤d) (hn:n=2*d+p)
    (hpar:(d*p)%2=0) (hne42:(d,p)≠(4,2)) (hne43:(d,p)≠(4,3))
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=d+p-1)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (hcheap:(edgeSet A).card+2*d+3≤2*n+HubEndpointCheck.sFor d p) :
    ∃ x,GraphClassRows.d A x=d+p-1 := by
  let k:=d+p-1
  have hk:5≤k:=by dsimp [k]; omega
  have hnk:n=k+1+d:=by dsimp [k]; omega
  have hEd:n≤(edgeSet A).card:=(core_degree_excess A Q (by omega :2≤k) (by omega:k+1<n) hs hl hAQ hQsym hQdeg hQloop hcover hconn).1
  have hdeg:∀ x,GraphClassRows.d A x≤k:=by
    intro x
    have hsub:nbr A x⊆univ.filter (Q x):=fun y hy=>mem_filter.mpr ⟨mem_univ _,hAQ x y (mem_filter.mp hy).2⟩
    have hh:=card_le_card hsub
    rw [nbr_card,hQdeg] at hh
    exact hh
  by_contra! hno
  have hlt:∀ x,GraphClassRows.d A x<k:=fun x=>Nat.lt_of_le_of_ne (hdeg x) (hno x)
  have hS:=HubEndpointCheck.sFor_le_dminus2 hd hp hpd hpar hne42 hne43
  by_cases hp6:6≤p
  · have hS' := HubEndpointCheck.sFor_le_dminus3_large_p hd hp6 hpd hpar
    have hlow:=window_no_full_degree_lower A Q hk (by omega:3≤d) hnk hs hl hAQ hQsym hQdeg hQloop hcover hconn hlt
    dsimp [k] at hlow
    omega
  · have hn11 :11≤n:=by
      by_contra! h
      have he:d=4∧p=2:=by omega
      exact hne42 (Prod.ext he.1 he.2)
    have hlow:=window_no_full_degree_sharp A Q hk (by omega:3≤d) (by dsimp [k]; omega:k-4≤d) hnk hn11
      hs hl hAQ hQsym hQdeg hQloop hcover hconn hlt
    dsimp [k] at hlow
    omega
#print axioms connected_cheap_window_implies_full_degree
end ShapeReduction
