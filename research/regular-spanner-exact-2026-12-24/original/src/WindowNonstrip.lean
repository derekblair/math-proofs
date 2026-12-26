import WindowShoulder
import WindowCaseCUpper
open HubEndpointCheck
namespace ShapeReduction
theorem window_pj_even {d p:ℕ} (hpd:p≤d+1) (hpar:(d*p)%2=0):
 (p*(d+1-p))%2=0:=by
  by_cases hp:p%2=0
  · simp [Nat.mul_mod,hp]
  · have hp1:p%2=1:=by omega
    rw [Nat.mul_mod,hp1,mul_one,Nat.mod_mod] at hpar
    have hj:(d+1-p)%2=0:=by omega
    simp [Nat.mul_mod,hj]
theorem window_nonstrip_upper (d p q:ℕ) (hp:2≤p) (hpd:p≤d+1)
 (hj:1≤d+1-p) (hpar:(d*p)%2=0) (hq:1≤q)
 (hstrip:¬(3≤p∧3*p≤d+1-p∧d+1-p≤4*p-3)):
 GoodSeed (d+p-1) (q*(d+p)+d) (q*(d+p)+d-q+(p-1+sFor d p)):=by
  have hpar':=(window_pj_even hpd hpar)
  by_cases hsmall:d+1-p≤2*p
  · exact window_caseC_upper d p q hp hq hj hsmall hpar'
  · let j:=d+1-p
    let c:=j/(2*p)
    let r:=j%(2*p)
    have hdiv:2*p*c+r=j:=by
      dsimp [c,r]
      simpa [add_comm] using (Nat.mod_add_div j (2*p))
    have hr:r<2*p:=Nat.mod_lt _ (by omega)
    have hc:1≤c:=by
      by_contra hn
      have hc0:c=0:=Nat.eq_zero_of_not_pos hn
      rw [hc0,mul_zero,zero_add] at hdiv
      have hj':2*p<j:=by exact Nat.lt_of_not_ge hsmall
      omega
    have hpr:(p*r)%2=0:=by
      have hh:p*j=p*(2*p*c)+p*r:=by rw [←hdiv,mul_add]
      have hv:p*(2*p*c)=2*(p*p*c):=by ring
      rw [hv] at hh
      change (p*j)%2=0 at hpar'
      omega
    by_cases he:2≤c∨r<p
    · exact window_caseD_upper d p c r q hp hc hr hdiv.symm hpd hpr he hq
    · have hc1:c=1:=by omega
      rw [hc1,mul_one] at hdiv
      have hj3:3*p≤j:=by omega
      have hj4:j<4*p:=by omega
      have hsh:j=4*p-2∨j=4*p-1:=by
        by_cases hp3:3≤p
        · by_contra h
          exact hstrip ⟨hp3,hj3,by omega⟩
        · omega
      exact window_shoulder_upper d p q hp hpd hsh hpar' hq
#print axioms window_nonstrip_upper
end ShapeReduction
