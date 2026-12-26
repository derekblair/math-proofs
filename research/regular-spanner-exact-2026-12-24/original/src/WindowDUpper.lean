import WindowCaseD
import WindowSeedExtend
open HubEndpointCheck
namespace ShapeReduction
theorem sFor_caseD (d p c r:ℕ) (hp:2≤p) (hc:1≤c) (hr:r<2*p)
 (hj:d+1-p=2*p*c+r) (hcase:2≤c∨r<p):
 sFor d p=d+1-p-c:=by
  let j:=d+1-p
  have hj':j=2*p*c+r:=hj
  have hdiv:j/(2*p)=c:=by
    rw [hj',Nat.mul_add_div (by omega)]
    rw [Nat.div_eq_of_lt hr,add_zero]
  have hstrip:strip p j=0:=by
    unfold strip
    split
    · rename_i h
      rcases hcase with h2|h2
      · have hh:4*p≤2*p*c:=by nlinarith only [Nat.mul_le_mul_left (2*p) h2]
        omega
      · have hc1:c=1:=by
          by_contra hn
          have hh:4*p≤2*p*c:=by nlinarith only [Nat.mul_le_mul_left (2*p) (show 2≤c by omega)]
          omega
        rw [hc1,mul_one] at hj'
        omega
    · rfl
  let m:=j+1-c
  have hjm:j=m+c-1:=by
    have hpc:c≤2*p*c:=by nlinarith only [Nat.mul_le_mul_right c (show 1≤2*p by omega)]
    omega
  have hm:2*p≤m:=by
    have hpc:2*p*(c-1)+2*p=2*p*c:=by
      have h:c-1+1=c:=by omega
      nlinarith only [h]
    have hh:c-1≤2*p*(c-1):=by nlinarith only [Nat.mul_le_mul_right (c-1) (show 1≤2*p by omega)]
    dsimp [m]; omega
  have hm':c-1≤m-2*p:=by
    have hpc:2*p*(c-1)+2*p=2*p*c:=by
      have h:c-1+1=c:=by omega
      nlinarith only [h]
    have hh:2*(c-1)≤2*p*(c-1):=Nat.mul_le_mul_right _ (by omega)
    dsimp [m]; omega
  have hsq:2*p*j≤m*m:=by
    have hh:=Nat.mul_le_mul hm hm'
    have hmul:m*(m-2*p)+m*(2*p)=m*m:=by rw [←Nat.mul_add]; congr 1; omega
    have hprod:2*p*j=2*p*m+2*p*(c-1):=by
      have he:j=m+(c-1):=by omega
      rw [he,mul_add]
    nlinarith only [hh,hmul,hprod]
  have hmax:cr (2*p*j)≤m:=(cr_le_iff _ _).mpr hsq
  change max (cr (2*p*j)) (j+1-j/(2*p))+strip p j-1=j-c
  rw [hdiv,hstrip,max_eq_right hmax]
  omega
theorem window_caseD_upper (d p c r q:ℕ) (hp:2≤p) (hc:1≤c) (hr:r<2*p)
 (hj:d+1-p=2*p*c+r) (hpd:p≤d+1) (hpar:(p*r)%2=0)
 (hcase:2≤c∨r<p) (hq:1≤q):
 GoodSeed (d+p-1) (q*(d+p)+d) (q*(d+p)+d-q+(p-1+sFor d p)):=by
  rw [sFor_caseD d p c r hp hc hr hj hcase]
  exact window_seed_extend (by omega) (by omega) hq (window_caseD_seed d p c r hp hc hr hj hpd hpar hcase)
#print axioms window_caseD_upper
end ShapeReduction
