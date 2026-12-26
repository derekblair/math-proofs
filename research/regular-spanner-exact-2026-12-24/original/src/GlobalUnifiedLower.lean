import GlobalTwoExcept7
import GlobalLowFinal
import HighExceptions
import SevenTwoExact
import SixFinal
import DivisibleExact
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
def regularExcess (k r:ℕ) : ℕ :=
  if r=0 then 0 else if k=2∨k=4 then 1 else if k=3 then 2
  else if (k,r)=(5,4) then 3 else if (k,r)=(6,4) then 4 else if (k,r)=(7,2) then 4
  else if 2*r≤k then if r=1 then k-3 else k-r
  else k-r+HubEndpointCheck.sFor r (k+1-r)
theorem p_one_window_excess (k:ℕ) (hk:5≤k) (hpar:k%2=0) : HubEndpointCheck.sFor k 1=k/2 := by
  unfold HubEndpointCheck.sFor HubEndpointCheck.strip
  simp only [Nat.add_sub_cancel, Nat.mul_one , show ¬3≤(1:ℕ) by decide,false_and,ite_false,add_zero]
  have h:=Nat.mod_add_div k 2
  have hsq:2*k≤(k/2+1)*(k/2+1):=by
    have hh:3≤k/2:=by omega
    nlinarith
  have hcr:HubEndpointCheck.cr (2*k)≤k+1-k/2:=by
    apply (HubEndpointCheck.cr_le_iff _ _).2
    have he:k+1-k/2=k/2+1:=by omega
    rw [he]
    exact hsq
  rw [max_eq_right hcr]
  omega
theorem seed_regular_excess_parity {n k q r p:ℕ} (hn:n=q*(k+1)+r)
 (hkp:k+1=r+p) (hnk:(n*k)%2=0) : (r*p)%2=0 := by
  by_cases hr:r%2=0
  · rw [Nat.mul_mod,hr,zero_mul]; decide
  by_cases hp:p%2=0
  · rw [Nat.mul_mod,hp,mul_zero]; decide
  have hr1:r%2=1:=by omega
  have hp1:p%2=1:=by omega
  have hk1:k%2=1:=by omega
  have hn1:n%2=1:=by
    rw [hn,Nat.add_mod,Nat.mul_mod]
    have h:(k+1)%2=0:=by omega
    rw [h,mul_zero,hr1]; decide
  rw [Nat.mul_mod,hn1,hk1] at hnk
  contradiction
theorem regular_spanner_global_lower {k n e:ℕ} (hk:1≤k) (hn:k+1≤n)
 (h:GoodSeed k n e) : n-n/(k+1)+regularExcess k (n%(k+1))≤e := by
  let q:=n/(k+1)
  let r:=n%(k+1)
  have hq:1≤q:=(Nat.le_div_iff_mul_le (by omega:0<k+1)).2 (by simpa using hn)
  have hr:r≤k:=by have hh:=Nat.mod_lt n (by omega:0<k+1); omega
  have hnr:n=q*(k+1)+r:=by
    have hh:=Nat.div_add_mod n (k+1)
    rw [mul_comm] at hh
    exact hh.symm
  have hqle:q≤n:=Nat.div_le_self _ _
  by_cases hr0:r=0
  · have hh:=(divisible_exact (k:=k) (n:=n) hr0).2 e h
    change n-q+regularExcess k r≤e
    simpa only [regularExcess,hr0,ite_true,add_zero] using hh
  have hrpos:1≤r:=by omega
  by_cases hk2:k=2∨k=4
  · have hh:=(lowEven_nonzero_exact hk2 hn hr0).2 e h
    change n-q+regularExcess k r≤e
    simpa only [regularExcess,hr0,ite_false,hk2,ite_true] using hh
  obtain ⟨A,Q,hs,hl,hQs,hQl,hQd,hAQ,hCov,he⟩:=h
  have hpar:=Q_regular_parity Q hQs hQl hQd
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
    have hh:=(cubic_nonzero_exact hn hr2).2 e ⟨A,Q,hs,hl,hQs,hQl,hQd,hAQ,hCov,he⟩
    simp [regularExcess,show n%4=2 from hr2]
    exact hh
  have hk5:5≤k:=by omega
  by_cases hex5:(k,r)=(5,4)
  · have hk':k=5:=congrArg Prod.fst hex5
    have hr':r=4:=congrArg Prod.snd hex5
    subst k
    have hn':n=q*6+4:=by omega
    have hh: q*5+7≤e:=by apply (fiveFourExact hq).2 e; rw [←hn']; exact ⟨A,Q,hs,hl,hQs,hQl,hQd,hAQ,hCov,he⟩
    change n-q+regularExcess 5 r≤e
    rw [hr',show regularExcess 5 4=3 from rfl]
    omega
  by_cases hex6:(k,r)=(6,4)
  · have hk':k=6:=congrArg Prod.fst hex6
    have hr':r=4:=congrArg Prod.snd hex6
    subst k
    have hn':n=q*7+4:=by omega
    have hh:q*6+8≤e:=by apply (sixFourExact hq).2 e; rw [←hn']; exact ⟨A,Q,hs,hl,hQs,hQl,hQd,hAQ,hCov,he⟩
    change n-q+regularExcess 6 r≤e
    rw [hr',show regularExcess 6 4=4 from rfl]
    omega
  by_cases hex7:(k,r)=(7,2)
  · have hk':k=7:=congrArg Prod.fst hex7
    have hr':r=2:=congrArg Prod.snd hex7
    subst k
    have hn':n=q*8+2:=by omega
    have hh:q*7+6≤e:=by apply (sevenTwoExact hq).2 e; rw [←hn']; exact ⟨A,Q,hs,hl,hQs,hQl,hQd,hAQ,hCov,he⟩
    change n-q+regularExcess 7 r≤e
    rw [hr',show regularExcess 7 2=4 from rfl]
    omega
  change n-q+regularExcess k r≤e
  simp only [regularExcess,hr0,hk2,hk3,hex5,hex6,hex7,ite_false]
  by_cases hlo:2*r≤k
  · rw [ite_eq_left hlo]
    by_cases hr2:r=2
    · have hk7:k≠7:=fun h=>hex7 (Prod.ext h hr2)
      have hn':n=q*(k+1)+2:=by rw [hnr,hr2]
      have hh:=original_global_two_residue_except7 A Q hk5 hk7 hn' hs hl hAQ hQs hQd hQl hCov
      rw [he] at hh
      rw [hr2]
      simp
      omega
    · have hh:=original_global_low_residue_lower A Q hk5 hrpos hr hr2 hnr hs hl hAQ hQs hQd hQl hCov
      rw [he] at hh
      omega
  rw [ite_eq_right hlo]
  let p:=k+1-r
  have hkp:k+1=r+p:=by dsimp [p]; omega
  have hp:1≤p:=by dsimp [p]; omega
  have hpd:p≤r:=by omega
  have hpar':(r*p)%2=0:=seed_regular_excess_parity hnr hkp hpar
  by_cases hp1:p=1
  · have hrk:r=k:=by omega
    have hkpar:k%2=0:=by rw [hp1,mul_one,hrk] at hpar'; exact hpar'
    have hh:=original_global_rigidity_cost_lower A Q hk5 hr0 hs hl hAQ hQs hQd hQl hCov
    rw [he] at hh
    change n-q+(k-r+HubEndpointCheck.sFor r p)≤e
    rw [hrk,hp1,p_one_window_excess k hk5 hkpar]
    change n+(k+1)/2≤e+q at hh
    omega
  have hp2:2≤p:=by omega
  have hd:4≤r:=by
    by_contra! h
    have hr3:r=3:=by omega
    have hp3:p=3:=by omega
    rw [hr3,hp3] at hpar'
    contradiction
  have hne42:(r,p)≠(4,2):=by
    intro h
    have hd':r=4:=congrArg Prod.fst h
    have hp':p=2:=congrArg Prod.snd h
    exact hex5 (Prod.ext (by omega) hd')
  have hne43:(r,p)≠(4,3):=by
    intro h
    have hd':r=4:=congrArg Prod.fst h
    have hp':p=3:=congrArg Prod.snd h
    exact hex6 (Prod.ext (by omega) hd')
  have hn':n=q*(r+p)+r:=by rw [←hkp]; exact hnr
  have hQd':∀ x,(univ.filter (Q x)).card=r+p-1:=fun x=>(hQd x).trans (by omega)
  have hh:=original_global_window_lower A Q hd hp2 hpd hn' hpar' hne42 hne43 hs hl hAQ hQs hQd' hQl hCov
  rw [he] at hh
  change n-q+(k-r+HubEndpointCheck.sFor r p)≤e
  omega
#print axioms regular_spanner_global_lower
end ShapeReduction
