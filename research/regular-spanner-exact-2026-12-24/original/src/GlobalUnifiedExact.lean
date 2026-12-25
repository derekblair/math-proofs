import WindowAllUpper
import LowResidueSeedUpper
import OneSeedUpper
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
theorem regular_spanner_global_upper {k n:ℕ} (hk:1≤k) (hn:k+1≤n) (hpar:(n*k)%2=0):
 GoodSeed k n (n-n/(k+1)+regularExcess k (n%(k+1))) := by
  let q:=n/(k+1)
  let r:=n%(k+1)
  have hq:1≤q:=(Nat.le_div_iff_mul_le (by omega:0<k+1)).2 (by simpa using hn)
  have hr:r≤k:=by have hh:=Nat.mod_lt n (by omega:0<k+1); omega
  have hnr:n=q*(k+1)+r:=by
    have hh:=Nat.div_add_mod n (k+1)
    rw [mul_comm] at hh
    exact hh.symm
  have hqle:q≤n:=Nat.div_le_self _ _
  change GoodSeed k n (n-q+regularExcess k r)
  by_cases hr0:r=0
  · rw [show regularExcess k r=0 from by simp [regularExcess,hr0],add_zero]
    exact (divisible_exact (k:=k) (n:=n) hr0).1
  have hrpos:1≤r:=by omega
  by_cases hk2:k=2∨k=4
  · rw [show regularExcess k r=1 from by simp [regularExcess,hr0,hk2]]
    exact (lowEven_nonzero_exact hk2 hn hr0).1
  by_cases hk1:k=1
  · subst k
    have hnn:n%2=0:=by simpa using hpar
    exact (hr0 hnn).elim
  by_cases hk3:k=3
  · subst k
    have hn2:n%2=0:=by
      rw [Nat.mul_mod] at hpar
      by_contra hno
      have hh:n%2=1:=by omega
      rw [hh] at hpar
      contradiction
    have hr2:r=2:=by
      change r≤3 at hr
      have hh:r%2=n%2:=by rw [show n=q*(3+1)+r from hnr,Nat.add_mod,Nat.mul_mod]; simp
      omega
    rw [hr2,show regularExcess 3 2=2 from rfl]
    exact (cubic_nonzero_exact hn hr2).1
  have hk5:5≤k:=by omega
  by_cases hex5:(k,r)=(5,4)
  · have hk':k=5:=congrArg Prod.fst hex5
    have hr':r=4:=congrArg Prod.snd hex5
    subst k
    have hn':n=q*6+4:=by omega
    rw [hr',show regularExcess 5 4=3 from rfl]
    have hh:=(fiveFourExact hq).1
    rw [←hn',show q*5+7=n-q+3 by omega] at hh
    exact hh
  by_cases hex6:(k,r)=(6,4)
  · have hk':k=6:=congrArg Prod.fst hex6
    have hr':r=4:=congrArg Prod.snd hex6
    subst k
    have hn':n=q*7+4:=by omega
    rw [hr',show regularExcess 6 4=4 from rfl]
    have hh:=(sixFourExact hq).1
    rw [←hn',show q*6+8=n-q+4 by omega] at hh
    exact hh
  by_cases hex7:(k,r)=(7,2)
  · have hk':k=7:=congrArg Prod.fst hex7
    have hr':r=2:=congrArg Prod.snd hex7
    subst k
    have hn':n=q*8+2:=by omega
    rw [hr',show regularExcess 7 2=4 from rfl]
    have hh:=(sevenTwoExact hq).1
    rw [←hn',show q*7+6=n-q+4 by omega] at hh
    exact hh
  simp only [regularExcess,hr0,hk2,hk3,hex5,hex6,hex7,ite_false]
  by_cases hlo:2*r≤k
  · rw [ite_eq_left hlo]
    by_cases he:r=1
    · rw [ite_eq_left he]
      have hn':n=q*(k+1)+1:=by omega
      have hh:=residue_one_seed_upper hk5 hq (by rw [←hn']; exact hpar)
      rwa [←hn'] at hh
    · rw [ite_eq_right he]
      have hh:=low_residue_seed_upper hq (show 2≤r by omega) hlo (by rw [←hnr]; exact hpar)
      rwa [←hnr] at hh
  rw [ite_eq_right hlo]
  let p:=k+1-r
  have hkp:k+1=r+p:=by dsimp [p]; omega
  have hp:1≤p:=by dsimp [p]; omega
  have hpd:p≤r:=by omega
  have hpar':(r*p)%2=0:=seed_regular_excess_parity hnr hkp hpar
  change GoodSeed k n (n-q+(k-r+HubEndpointCheck.sFor r p))
  by_cases hp1:p=1
  · have hrk:r=k:=by omega
    have hkpar:k%2=0:=by rw [hp1,mul_one,hrk] at hpar'; exact hpar'
    have hn':n=q*(k+1)+k:=by omega
    rw [hrk,hp1,Nat.sub_self,zero_add]
    have hh:=window_one_seed_upper hk5 hq hkpar
    rwa [←hn'] at hh
  · have hh:=window_all_upper r p q (by omega) (by omega) (by omega) hpar' hq
    have hk':r+p-1=k:=by omega
    have hsize:q*(r+p)+r=n:=by rw [←hkp,←hnr]
    have hcost:p-1=k-r:=by omega
    rwa [hk',hsize,hcost] at hh
theorem regular_spanner_exact {k n:ℕ} (hk:1≤k) (hn:k+1≤n) (hpar:(n*k)%2=0):
 GoodSeed k n (n-n/(k+1)+regularExcess k (n%(k+1)))∧
 ∀ e,GoodSeed k n e→n-n/(k+1)+regularExcess k (n%(k+1))≤e :=
 ⟨regular_spanner_global_upper hk hn hpar,fun _=>regular_spanner_global_lower hk hn⟩
#print axioms regular_spanner_global_upper
#print axioms regular_spanner_exact
end ShapeReduction
