import WindowCaseC
import WindowSeedExtend
open HubEndpointCheck
namespace ShapeReduction
theorem sFor_caseC (d p:ℕ) (hp:2≤p) (hj:1≤d+1-p) (hj2:d+1-p≤2*p):
 sFor d p=cr (2*p*(d+1-p))-1 := by
  let j:=d+1-p
  have hstrip:strip p j=0:=by
    unfold strip
    split
    · rename_i h
      have hh:=h.2.1
      omega
    · rfl
  have hm:j+1-j/(2*p)≤cr (2*p*j):=by
    by_cases he:j=2*p
    · rw [he]
      have hdiv:2*p/(2*p)=1:=Nat.div_self (by omega)
      rw [hdiv]
      have hle:2*p≤cr (2*p*(2*p)):=by
        by_contra! h
        have hh:2*p*(2*p)≤cr (2*p*(2*p))*cr (2*p*(2*p)):=
          (cr_le_iff _ _).mp (le_refl _)
        exact (not_le_of_gt (Nat.mul_self_lt_mul_self h)) hh
      omega
    · have hdiv:j/(2*p)=0:=Nat.div_eq_of_lt (by omega)
      rw [hdiv,Nat.sub_zero]
      by_contra! h
      have hle:cr (2*p*j)≤j:=by omega
      have hl:2*p*j≤j*j:=(cr_le_iff _ _).mp hle
      have hlt:j*j<2*p*j:=Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
  change max (cr (2*p*j)) (j+1-j/(2*p))+strip p j-1=cr (2*p*j)-1
  rw [max_eq_left hm,hstrip,add_zero]
theorem window_caseC_upper (d p q:ℕ) (hp:2≤p) (hq:1≤q) (hj:1≤d+1-p) (hj2:d+1-p≤2*p)
 (hpar:(p*(d+1-p))%2=0):
 GoodSeed (d+p-1) (q*(d+p)+d) (q*(d+p)+d-q+(p-1+sFor d p)) := by
  rw [sFor_caseC d p hp hj hj2]
  exact window_seed_extend (by omega) (by omega) hq (window_caseC_seed d p hp hj hj2 hpar)
#print axioms window_caseC_upper
end ShapeReduction
