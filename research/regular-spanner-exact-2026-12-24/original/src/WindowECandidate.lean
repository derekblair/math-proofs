import WindowRootSplit
open HubEndpointCheck
namespace ShapeReduction
theorem window_stripE_candidate (d p r α q:ℕ) (hp:3≤p) (hr:p≤r) (hr2:r≤2*p-3)
 (hα:α<p) (hj:d+1-p=2*p+r) (hpd:p≤d+1) (hpar:(d*p)%2=0) (hq:1≤q):
 let t:=α+cr (2*p*(r-α))-1-r
 GoodSeed (d+p-1) (q*(d+p)+d) (q*(d+p)+d-q+(p-1+(d+1-p-1+t))) := by
  let s:=cr (2*p*(r-α))
  let b:=(s+1)/2
  let c:=s/2
  let ε:=2*c*b-p*(r-α)
  let m:=ε/2
  let δ:=decide (ε%2=1)
  let t:=α+s-1-r
  have hh:=root_split_bounds p (r-α) hp (by omega) (by omega)
  change 1≤c ∧ 2≤b ∧ c≤p ∧ b≤p ∧ c+b=s ∧ p*(r-α)≤2*c*b ∧ ε<2*c at hh
  obtain ⟨hc,hb,hcp,hbp,hbc,hbal,hε⟩:=hh
  have ht:r-α+1≤s:=by
    by_contra hn
    have hle:s≤r-α:=by omega
    have hh:2*p*(r-α)≤(r-α)*(r-α):=(cr_le_iff _ _).mp hle
    have hlt:(r-α)*(r-α)<2*p*(r-α):=Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hm:m<c:=by dsimp [m]; omega
  have hδ:(if δ then 1 else 0)=ε%2:=by
    by_cases h:ε%2=1
    · simp [δ,h]
    · have h0:ε%2=0:=by omega
      simp [δ,h0]
  have hεeq:2*m+(if δ then 1 else 0)=ε:=by rw [hδ]; dsimp [m]; omega
  have hpar':(p*(d+1-p))%2=0:=window_pj_even hpd hpar
  have hpr:(p*r)%2=0:=by
    rw [hj,mul_add,show p*(2*p)=2*p*p from by ring] at hpar'
    have he:(2*p*p)%2=0:=by rw [Nat.mul_assoc]; simp
    omega
  have hdecomp:p*r=p*α+p*(r-α):=by
    rw [←mul_add]
    congr 1
    omega
  have hprod:(2*c*b)%2=0:=by rw [Nat.mul_assoc]; simp
  have hparδ:(p*α)%2=if δ then 1 else 0:=by
    rw [hδ]
    dsimp [ε]
    omega
  have hbaleq:2*((p+α)*p+b*c)=(d+1-p)*p+(p*α+2*m+(if δ then 1 else 0)):=by
    rw [show p*α+2*m+(if δ then 1 else 0)=p*α+ε from by rw [add_assoc,hεeq],hj]
    have hsum:ε+p*(r-α)=2*c*b:=by dsimp [ε]; omega
    nlinarith only [hsum,hdecomp]
  have hres:=window_stripE_seed d p α b c m δ hp hpd hα hb hbp hcp hm (by omega) (by omega) hparδ hbaleq
  have he:p+α+p+b+c-2=d+1-p-1+t:=by dsimp [t]; omega
  rw [he] at hres
  exact window_seed_extend (by omega) (by omega) hq hres
#print axioms window_stripE_candidate
end ShapeReduction
