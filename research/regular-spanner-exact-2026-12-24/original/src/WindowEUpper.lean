import WindowECandidate
open HubEndpointCheck
namespace ShapeReduction
theorem fold_min_attains {A:Type*} (f:A→ℕ) (xs:List A) (n:ℕ):
 (xs.foldl (fun a x=>min a (f x)) n=n)∨
 ∃ x∈xs,xs.foldl (fun a x=>min a (f x)) n=f x:=by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (min n (f x)) with h|⟨y,hy,h⟩
    · by_cases hle:n≤f x
      · exact Or.inl (h.trans (min_eq_left hle))
      · exact Or.inr ⟨x,List.mem_cons_self,h.trans (min_eq_right (by omega))⟩
    · exact Or.inr ⟨y,List.mem_cons_of_mem _ hy,h⟩
theorem strip_attains (p j:ℕ) (hp:3≤p) (hj:3*p≤j) (hj2:j≤4*p-3):
 strip p j=beta p (j-2*p)∨∃ α<p,strip p j=α+cr (2*p*(j-2*p-α))-1-(j-2*p):=by
  have h:=fold_min_attains (fun α=>α+cr (2*p*(j-2*p-α))-1-(j-2*p)) (List.range p) (beta p (j-2*p))
  unfold strip
  rw [ite_eq_left ⟨hp,hj,hj2⟩]
  simpa only [List.mem_range] using h
theorem sFor_strip (d p:ℕ) (hp:3≤p) (hj:3*p≤d+1-p) (hj2:d+1-p≤4*p-3):
 sFor d p=d+1-p-1+strip p (d+1-p):=by
  let j:=d+1-p
  have hdiv:j/(2*p)=1:=by
    apply (Nat.div_eq_iff (by omega)).mpr
    constructor <;> omega
  have hm:cr (2*p*j)≤j:=(cr_le_iff _ _).mpr (Nat.mul_le_mul_right _ (by omega))
  change max (cr (2*p*j)) (j+1-j/(2*p))+strip p j-1=j-1+strip p j
  rw [hdiv,add_tsub_cancel_right,max_eq_right hm]
  omega
theorem window_stripE_upper (d p q:ℕ) (hp:3≤p) (hj:3*p≤d+1-p) (hj2:d+1-p≤4*p-3)
 (hpd:p≤d+1) (hpar:(d*p)%2=0) (hq:1≤q)
 (hE:∃ α<p,strip p (d+1-p)=α+cr (2*p*(d+1-p-2*p-α))-1-(d+1-p-2*p)):
 GoodSeed (d+p-1) (q*(d+p)+d) (q*(d+p)+d-q+(p-1+sFor d p)):=by
  obtain ⟨α,hα,hstrip⟩:=hE
  rw [sFor_strip d p hp hj hj2,hstrip]
  exact window_stripE_candidate d p (d+1-p-2*p) α q hp (by omega) (by omega) hα (by omega) hpd hpar hq
#print axioms strip_attains
#print axioms window_stripE_upper
end ShapeReduction
