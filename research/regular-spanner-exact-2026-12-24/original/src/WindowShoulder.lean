import WindowMatchPack
open Finset Classical HubEndpointCheck
namespace ShapeReduction
theorem window_shoulder_seed (d p:ℕ) (hp:2≤p) (hpd:p≤d+1)
 (hj:d+1-p=4*p-2∨d+1-p=4*p-1)
 (hpar:(p*(d+1-p))%2=0):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+(d+1-p-1)):=by
  classical
  have hd:1≤d:=by omega
  rcases hj with hj|hj
  · let a:Fin 2→ℕ:=fun i=>if i=0 then p else p-1
    let b:Fin 2→ℕ:=fun _=>p
    have ha (i:Fin 2):1≤a i:=by dsimp [a]; split_ifs <;> omega
    have hap (i:Fin 2):a i≤p:=by dsimp [a]; split_ifs <;> omega
    have hRa:∑ i,a i≤d-1:=by simp [Fin.sum_univ_two,a]; omega
    have hXb:∑ i,b i≤d-1:=by simp [b]; omega
    have hbal:2*(∑ i,a i*b i)=(d+1-p)*p+2*0:=by
      simp [Fin.sum_univ_two,a,b]
      rw [hj]
      have hr:p-1+1=p:=by omega
      have hh:4*p-2+2=4*p:=by omega
      nlinarith only [hr,hh]
    have hres:=window_matching_packing hd (by omega) hpd a b ha hap (fun _=>by simp [b]) hRa hXb 0 0 (by simp [b]) hbal
    have hcount:∑ i,(a i+b i)-2=d+1-p-1:=by simp [Fin.sum_univ_two,a,b]; omega
    rwa [hcount] at hres
  · let a:Fin 2→ℕ:=fun _=>p
    let b:Fin 2→ℕ:=fun _=>p
    have he:p%2=0:=by
      rw [hj,Nat.mul_mod] at hpar
      have hh:(4*p-1)%2=1:=by omega
      rwa [hh,mul_one,Nat.mod_mod] at hpar
    have ha (i:Fin 2):1≤a i:=by dsimp [a]; omega
    have hRa:∑ i,a i≤d-1:=by simp [a]; omega
    have hXb:∑ i,b i≤d-1:=by simp [b]; omega
    have hbal:2*(∑ i,a i*b i)=(d+1-p)*p+2*(p/2):=by
      simp [a,b]
      rw [hj]
      have hh:4*p-1+1=4*p:=by omega
      have hp2:2*(p/2)=p:=by omega
      rw [hp2]
      nlinarith only [hh]
    have hres:=window_matching_packing hd (by omega) hpd a b ha (fun _=>by simp [a]) (fun _=>by simp [b]) hRa hXb 0 (p/2) (by dsimp [b]; omega) hbal
    have hcount:∑ i,(a i+b i)-2=d+1-p-1:=by simp [a,b]; omega
    rwa [hcount] at hres
theorem sFor_shoulder (d p:ℕ) (hp:2≤p) (hj:d+1-p=4*p-2∨d+1-p=4*p-1):
 sFor d p=d+1-p-1:=by
  let j:=d+1-p
  have h1:2*p≤j:=by rcases hj with hj|hj <;> omega
  have h2:j<4*p:=by rcases hj with hj|hj <;> omega
  have h3:4*p-3<j:=by rcases hj with hj|hj <;> omega
  have hdiv:j/(2*p)=1:=by
    apply (Nat.div_eq_iff (by omega)).mpr
    constructor <;> omega
  have hstrip:strip p j=0:=by unfold strip; split <;> first | rfl | omega
  have hroot:cr (2*p*j)≤j:=(cr_le_iff _ _).mpr (Nat.mul_le_mul_right j h1)
  change max (cr (2*p*j)) (j+1-j/(2*p))+strip p j-1=j-1
  rw [hdiv,hstrip,add_tsub_cancel_right,max_eq_right hroot,add_zero]
theorem window_shoulder_upper (d p q:ℕ) (hp:2≤p) (hpd:p≤d+1)
 (hj:d+1-p=4*p-2∨d+1-p=4*p-1)
 (hpar:(p*(d+1-p))%2=0) (hq:1≤q):
 GoodSeed (d+p-1) (q*(d+p)+d) (q*(d+p)+d-q+(p-1+sFor d p)):=by
  rw [sFor_shoulder d p hp hj]
  exact window_seed_extend (by omega) (by omega) hq (window_shoulder_seed d p hp hpd hj hpar)
#print axioms window_shoulder_upper
end ShapeReduction
