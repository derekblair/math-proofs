
import StripGenericComplete
namespace WindowStructure
theorem strip_main_pair_bound {p j q T e : ℕ} (hp : 3≤p) (hj : j≤4*p-3)
    (hT : 6*T≤p+6) (he : e+2≤j+T)
    (hsupply : (2*p-1)*(j+q)≤2*p*e) : 2*q≤p := by
  by_contra! hq
  have hq' : p+1≤2*q := by omega
  have hmul:=Nat.mul_le_mul_left (2*p-1) hq'
  have hE:=Nat.mul_le_mul_left (2*p) he
  have hTb:=Nat.mul_le_mul_left (2*p) hT
  zify [show 1≤2*p by omega,show 3≤4*p by omega] at *
  have hP:=mul_nonneg (show 0≤(p:ℤ)-3 by omega) (show 0≤(p:ℤ) by positivity)
  nlinarith only [hmul,hE,hTb,hsupply,hj,hP,hp]

theorem strip_few_other_singles {p q D Y : ℕ} (hp : 3≤p) (hq : 2*q≤p)
    (hD : 4*D≤3*p) (hSupply : (p-q)*Y+2*q*(p-q)≤p*D) :
    Y≤p+1-q ∧ Y≤2*(p-q) := by
  have hqp : q≤p := by omega
  have hDmul:=Nat.mul_le_mul_left p hD
  constructor
  · by_contra! h
    have hY : p+2≤Y+q := by omega
    have hm:=Nat.mul_le_mul_left (p-q) hY
    zify [hqp,show q≤p+1 by omega] at *
    have hs:=mul_nonneg (show 0≤(p:ℤ)-2*q by omega) (show 0≤(p:ℤ)+2*q by positivity)
    have hq1:=mul_nonneg (show 0≤(p:ℤ)-2*q by omega) (by decide : 0≤(2:ℤ))
    nlinarith only [hSupply,hDmul,hm,hs,hq1,hp]
  · by_contra! h
    have hY : 2*(p-q)+1≤Y := by omega
    have hm:=Nat.mul_le_mul_left (p-q) hY
    zify [hqp] at *
    have hpq:=mul_nonneg (show 0≤(p:ℤ)-2*q by omega) (show 0≤(p:ℤ) by positivity)
    nlinarith only [hSupply,hDmul,hm,hpq,hp,hq]
#print axioms strip_main_pair_bound
#print axioms strip_few_other_singles

def stripMultiU (p q s : ℕ) : ℕ :=
  min (2*p*p*(s-1)/(2*p-1)) (min (p*s) (min (s*(s-1)) ((s*s+q*q)/2)))
def stripMultiB (p T : ℕ) := if p=3 then 2 else 2*T+1
def stripMultiSmallTest (p : ℕ) : Bool :=
  (List.range' p (p-2)).all fun r =>
    let j:=2*p+r
    let T:=HubEndpointCheck.strip p j
    let e:=j+T-2
    let B:=stripMultiB p T
    let A:=p+B+1
    (List.range (p/2+1)).all fun q=>
      decide (A*e < p*j+2*q*(p-q)+B*(j+3*p/4+1)) &&
      (List.range' 1 (e+1)).all fun s=>decide (stripMultiU p q s+B*s≤A*max 1 (s-1))
set_option maxHeartbeats 10000000 in
theorem stripMultiSmallTest_all (p : ℕ) (hp : 3≤p) (hp' : p≤12) :
    stripMultiSmallTest p=true := by
  interval_cases p <;> decide +kernel
#print axioms stripMultiSmallTest_all


theorem stripMultiSmallTest_sound {p r q : ℕ} (hp : 3≤p) (hp' : p≤12)
    (hr : p≤r) (hr' : r≤2*p-3) (hq : 2*q≤p) :
    let j:=2*p+r
    let T:=HubEndpointCheck.strip p j
    let e:=j+T-2
    let B:=stripMultiB p T
    let A:=p+B+1
    A*e < p*j+2*q*(p-q)+B*(j+3*p/4+1) ∧
    ∀ s,1≤s→s≤e+1→stripMultiU p q s+B*s≤A*max 1 (s-1) := by
  have h:=stripMultiSmallTest_all p hp hp'
  unfold stripMultiSmallTest at h
  have hrmem : r∈List.range' p (p-2) := by rw [List.mem_range'_1]; omega
  have hR:=List.all_eq_true.mp h r hrmem
  have hqmem : q∈List.range (p/2+1) := List.mem_range.mpr (by omega)
  have hQ := List.all_eq_true.mp hR q hqmem
  simp only [Bool.and_eq_true] at hQ
  have hAnd:=hQ
  refine ⟨of_decide_eq_true hAnd.1,?_⟩
  intro s hs hs'
  have hsmem : s∈List.range' 1 (2*p+r+HubEndpointCheck.strip p (2*p+r)-2+1) := by
    rw [List.mem_range'_1]; omega
  exact of_decide_eq_true (List.all_eq_true.mp hAnd.2 s hsmem)

open Finset in
theorem stripMultiSmall_bound {ι : Type*} (Q : Finset ι) (s f : ι→ℕ) {p r q : ℕ}
    (hp : 3≤p) (hp' : p≤12) (hr : p≤r) (hr' : r≤2*p-3) (hq : 2*q≤p)
    (hlocal : ∀ i∈Q,1≤s i ∧ f i≤stripMultiU p q (s i))
    (hE : ∑ i∈Q,max 1 (s i-1)≤2*p+r+HubEndpointCheck.strip p (2*p+r)-2)
    (hdemand : p*(2*p+r)+2*q*(p-q)≤∑ i∈Q,f i) :
    4*(∑ i∈Q,s i)≤4*(2*p+r)+3*p := by
  classical
  let j:=2*p+r
  let T:=HubEndpointCheck.strip p j
  let E:=j+T-2
  let B:=stripMultiB p T
  let A:=p+B+1
  obtain ⟨hGlobal,hLocal⟩:=stripMultiSmallTest_sound hp hp' hr hr' hq
  change A*E < p*j+2*q*(p-q)+B*(j+3*p/4+1) at hGlobal
  change ∑ i∈Q,max 1 (s i-1)≤E at hE
  have hbound : ∀ i∈Q,f i+B*s i≤A*max 1 (s i-1) := by
    intro i hi
    have hi' := hlocal i hi
    have hcost : max 1 (s i-1)≤∑ k∈Q,max 1 (s k-1) :=
      single_le_sum (f:=fun k=>max 1 (s k-1)) (fun k hk=>Nat.zero_le _) hi
    have hsize : s i≤E+1 := by
      have hx:=le_max_right 1 (s i-1)
      omega
    have h:=hLocal (s i) hi'.1 hsize
    exact (Nat.add_le_add_right hi'.2 _).trans h
  have hsum := sum_le_sum hbound
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hsum
  have hE' := Nat.mul_le_mul_left A hE
  by_contra! hsig
  have hsig' : j+3*p/4+1≤∑ i∈Q,s i := by dsimp [j]; omega
  have hm := Nat.mul_le_mul_left B hsig'
  change p*j+2*q*(p-q)≤∑ i∈Q,f i at hdemand
  omega
#print axioms stripMultiSmallTest_sound
#print axioms stripMultiSmall_bound


theorem stripMulti_local_small_slack {p q s f : ℕ} (hp : 13≤p) (hq : 2*q≤p)
    (hs : 1≤s) (hsp : s≤p) (hf : f≤s*(s-1)) (hf2 : 2*f≤s*s+q*q) :
    (2*p-1)*f+(2*p-1)*(p-2)≤2*p*p*max 1 (s-1) := by
  by_cases hs1 : s=1
  · subst s
    simp at hf ⊢
    zify [show 1≤2*p by omega,show 2≤p by omega] at *
    nlinarith
  · rw [max_eq_right (show 1≤s-1 by omega)]
    by_cases hsp' : s=p
    · subst s
      have hsqp : (2*q:ℤ)≤p := by exact_mod_cast hq
      have hq2 := mul_nonneg (show 0≤(p:ℤ)-2*q by omega) (show 0≤(p:ℤ)+2*q by positivity)
      have hF : 8*(f:ℤ)≤5*(p:ℤ)^2 := by
        zify at hf2
        nlinarith only [hf2,hq2]
      have hm:=mul_nonneg (show 0≤2*(p:ℤ)-1 by omega) (show 0≤5*(p:ℤ)^2-8*f by omega)
      have hpB := mul_nonneg (show 0≤(p:ℤ)-5 by omega) (show 0≤(p:ℤ)^2 by positivity)
      zify [show 1≤2*p by omega,show 2≤p by omega,show 1≤p by omega]
      nlinarith only [hm,hpB,hp]
    · have hprod : (p-2)≤(s-1)*(p-s) := by
        have hm:=mul_nonneg (show 0≤(s:ℤ)-2 by omega) (show 0≤(p:ℤ)-1-s by omega)
        zify [show 2≤p by omega,show 1≤s by omega,hsp]
        nlinarith only [hm]
      have hmul := Nat.mul_le_mul_left (2*p) hprod
      have hfm := Nat.mul_le_mul_left (2*p-1) hf
      have hss := Nat.mul_le_mul_left s (show 1≤s-1 by omega)
      zify [show 1≤2*p by omega,show 2≤p by omega,show 1≤s by omega,hsp] at *
      nlinarith only [hmul,hfm,hss,hp]

theorem stripMulti_large_numeric {p T k D : ℕ} (hp : 13≤p)
    (hT : 6*T≤p+6) (hk : 10*(p-2)*k≤10*p*T+p)
    (hD : D≤T+2+k) : 4*D≤3*p := by
  by_contra! h
  have hm1:=Nat.mul_le_mul_left (p-2) hD
  have hm2:=Nat.mul_le_mul_left (p-2) (show 3*p+1≤4*D by omega)
  have hm3:=Nat.mul_le_mul_left (p-1) hT
  zify [show 2≤p by omega,show 1≤p by omega] at *
  have hP:=mul_nonneg (show 0≤(p:ℤ)-13 by omega) (show 0≤(p:ℤ) by positivity)
  nlinarith only [hm1,hm2,hm3,hk,hP,hp]
#print axioms stripMulti_local_small_slack
#print axioms stripMulti_large_numeric


open Finset in
theorem stripMulti_large_bound {ι : Type*} (Q : Finset ι) (s f : ι→ℕ) {p j q T E : ℕ}
    (hp : 13≤p) (hj : j≤4*p-3) (hq : 2*q≤p) (hT : 6*T≤p+6)
    (he : E+2≤j+T)
    (hlocal : ∀ i∈Q,1≤s i ∧ f i≤stripMultiU p q (s i))
    (hE : ∑ i∈Q,max 1 (s i-1)≤E)
    (hdemand : p*j≤∑ i∈Q,f i) :
    4*(∑ i∈Q,s i)≤4*j+3*p := by
  classical
  let S:=Q.filter fun i=>s i≤p
  let L:=Q.filter fun i=>p<s i
  let k:=S.card
  let b:=L.card
  let g:=fun i=>max 1 (s i-1)
  let F:=∑ i∈Q,f i
  let e:=∑ i∈Q,g i
  let σ:=∑ i∈Q,s i
  have hdis : Disjoint S L := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (not_lt_of_ge (mem_filter.mp hi).2) (mem_filter.mp hi').2
  have hpart : S∪L=Q := by
    ext i
    simp only [S,L,mem_union,mem_filter]
    constructor
    · tauto
    · intro hi
      by_cases h:s i≤p
      · exact Or.inl ⟨hi,h⟩
      · exact Or.inr ⟨hi,by omega⟩
  have hcard : k+b=Q.card := by rw [←card_union_of_disjoint hdis,hpart]
  have hE' : e≤E := hE
  have hF : p*j≤F := hdemand
  have hCost : p*b≤e := by
    have hh : ∑ i∈L,p≤∑ i∈L,g i := by
      apply sum_le_sum
      intro i hi
      have h:= (mem_filter.mp hi).2
      dsimp [g]; have hm:=le_max_right 1 (s i-1); omega
    simp at hh
    have hsub : ∑ i∈L,g i≤e := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
    dsimp [b]
    nlinarith only [hh,hsub]
  have hb4 : b≤4 := by
    by_contra! hn
    have hh:=Nat.mul_le_mul_left p (show 5≤b by omega)
    zify [show 3≤4*p by omega] at hj
    omega
  have hsigma : σ≤e+Q.card := by
    have hh : ∑ i∈Q,s i≤∑ i∈Q,(g i+1) := sum_le_sum (fun i hi=>by dsimp [g]; have hm:=le_max_right 1 (s i-1); omega)
    rw [sum_add_distrib] at hh
    simp at hh
    exact hh
  have hlow : ∀ i∈S,(2*p-1)*f i+(2*p-1)*(p-2)≤2*p*p*g i := by
    intro i hi
    obtain ⟨hiQ,his⟩:=mem_filter.mp hi
    obtain ⟨hs,hf⟩:=hlocal i hiQ
    have hU1 : f i≤(s i)*(s i-1) := le_trans hf (by unfold stripMultiU; omega)
    have hU2 : f i≤((s i)*(s i)+q*q)/2 := le_trans hf (by unfold stripMultiU; omega)
    have hU2': 2*f i≤s i*s i+q*q := by omega
    exact stripMulti_local_small_slack hp hq hs his hU1 hU2'
  have hhi : ∀ i∈L,(2*p-1)*f i≤2*p*p*g i := by
    intro i hi
    have hf:=(hlocal i (mem_filter.mp hi).1).2
    have hU : f i≤2*p*p*(s i-1)/(2*p-1) := le_trans hf (by unfold stripMultiU; exact min_le_left _ _)
    have hm:=(Nat.le_div_iff_mul_le (show 0<2*p-1 by omega)).mp hU
    have hg : s i-1≤g i := le_max_right _ _
    have hh:=Nat.mul_le_mul_left (2*p*p) hg
    nlinarith only [hm,hh]
  have hs1:=sum_le_sum hlow
  have hs2:=sum_le_sum hhi
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,←mul_sum] at hs1
  rw [←mul_sum,←mul_sum] at hs2
  have hsumF : (∑ i∈S,f i)+(∑ i∈L,f i)=F := by rw [←sum_union hdis,hpart]
  have hsumE : (∑ i∈S,g i)+(∑ i∈L,g i)=e := by rw [←sum_union hdis,hpart]
  have hs1' : (2*p-1)*(∑ i∈S,f i)+S.card*((2*p-1)*(p-2))≤2*p*p*(∑ i∈S,g i) := by simpa using hs1
  have hs3 : (2*p-1)*F+(2*p-1)*(p-2)*k≤2*p*p*e := by
    dsimp [k]
    nlinarith only [hs1',hs2,congrArg (fun x:ℕ=>(2*p-1)*x) hsumF,congrArg (fun x:ℕ=>2*p*p*x) hsumE]
  have hDE : 10*E≤21*(2*p-1) := by omega
  have hEF : e+2≤j+T := by omega
  have hM1:=Nat.mul_le_mul_left (2*p-1) hF
  have hM2:=Nat.mul_le_mul_left p (show 10*e≤21*(2*p-1) by omega)
  have hM3:=Nat.mul_le_mul_left ((2*p-1)*p) hEF
  have hk : 10*(p-2)*k≤10*p*T+p := by
    apply Nat.le_of_mul_le_mul_left (c:=2*p-1) _ (by omega)
    zify [show 1≤2*p by omega,show 2≤p by omega] at hs3 hM1 hM2 hM3 ⊢
    nlinarith only [hs3,hM1,hM2,hM3]
  by_cases hSig : σ≤j
  · change 4*σ≤4*j+3*p
    omega
  · let D:=σ-j
    have hD : D≤T+2+k := by dsimp [D]; omega
    have hbnd:=stripMulti_large_numeric hp hT hk hD
    change 4*σ≤4*j+3*p
    dsimp [D] at hbnd
    omega
#print axioms stripMulti_large_bound


open Finset in
theorem stripMulti_all_bounds {ι : Type*} (Q : Finset ι) (s f : ι→ℕ) {p r q Y : ℕ}
    (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (hlocal : ∀ i∈Q,1≤s i ∧ f i≤stripMultiU p q (s i))
    (hE : ∑ i∈Q,max 1 (s i-1)≤2*p+r+HubEndpointCheck.strip p (2*p+r)-2)
    (hBig : p<2*q → p*(2*p+r+q)≤∑ i∈Q,f i)
    (hSmall : 2*q≤p → p*(2*p+r)+2*q*(p-q)≤∑ i∈Q,f i)
    (hY : p*(2*p+r)+2*q*(p-q)+(p-q)*Y≤p*(∑ i∈Q,s i)) :
    2*q≤p ∧ 4*(∑ i∈Q,s i)≤4*(2*p+r)+3*p ∧ Y≤p+1-q ∧ Y≤2*(p-q) := by
  classical
  let j:=2*p+r
  let T:=HubEndpointCheck.strip p j
  let E:=j+T-2
  let e:=∑ i∈Q,max 1 (s i-1)
  let F:=∑ i∈Q,f i
  let σ:=∑ i∈Q,s i
  have hT0:=HubEndpointCheck.strip_bound_nat p j
  change T≤p/6+1 at hT0
  have hT : 6*T≤p+6 := by omega
  have hE' : e≤E := hE
  have he : e+2≤j+T := by
    have hj : 2≤j := by dsimp [j]; omega
    dsimp [E] at hE'
    omega
  have hq : 2*q≤p := by
    by_contra! h
    have hP : p*(j+q)≤F := hBig h
    have hF : (2*p-1)*F≤2*p*p*e := by
      have hh : ∀ i∈Q,(2*p-1)*f i≤2*p*p*max 1 (s i-1) := by
        intro i hi
        have hU : f i≤2*p*p*(s i-1)/(2*p-1) := (hlocal i hi).2.trans (min_le_left _ _)
        have hm:=(Nat.le_div_iff_mul_le (show 0<2*p-1 by omega)).mp hU
        have hh:=Nat.mul_le_mul_left (2*p*p) (le_max_right 1 (s i-1))
        nlinarith only [hm,hh]
      have hsum:=sum_le_sum hh
      rw [←mul_sum,←mul_sum] at hsum
      exact hsum
    have hM:=Nat.mul_le_mul_left (2*p-1) hP
    have hMain : (2*p-1)*(j+q)≤2*p*e := by
      apply Nat.le_of_mul_le_mul_left (c:=p) _ (by omega)
      nlinarith only [hF,hM]
    have hh:=strip_main_pair_bound hp (by dsimp [j]; omega) hT he hMain
    omega
  have hsmall:=hSmall hq
  have hσ : 4*σ≤4*j+3*p := by
    by_cases h : p≤12
    · exact stripMultiSmall_bound Q s f hp h hr hr' hq hlocal hE hsmall
    · have h13 : 13≤p := by omega
      have hDemand : p*j≤F := by change p*j+2*q*(p-q)≤F at hsmall; omega
      exact stripMulti_large_bound Q s f h13 (by dsimp [j]; omega) hq hT he hlocal (by exact le_rfl) hDemand
  have hY' : Y≤p+1-q ∧ Y≤2*(p-q) := by
    let D:=σ-j
    change p*j+2*q*(p-q)+(p-q)*Y≤p*σ at hY
    have hσj : j≤σ := by
      by_contra! h
      have hm:=Nat.mul_lt_mul_of_pos_left h (show 0<p by omega)
      omega
    have hD : 4*D≤3*p := by dsimp [D]; omega
    have hSupply : (p-q)*Y+2*q*(p-q)≤p*D := by
      have hEq : σ=j+D := by dsimp [D]; omega
      have hMul:=congrArg (fun x:ℕ=>p*x) hEq
      rw [Nat.mul_add] at hMul
      omega
    exact strip_few_other_singles hp hq hD hSupply
  exact ⟨hq,hσ,hY'.1,hY'.2⟩
#print axioms stripMulti_all_bounds

end WindowStructure
