
import StripCentreLemmas
open Finset GraphClassRows Classical
namespace WindowStructure
theorem strip_selector_forbidden {p r t : ℕ} (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (ht : t<HubEndpointCheck.strip p (2*p+r)) (α m : ℕ)
    (hα : α<p) (hm : m+α≤r+t) : stripG m<p*(r-α) := by
  by_contra! h
  have hG:=stripG_upper m
  have hcr : HubEndpointCheck.cr (2*p*(r-α))≤m+1 :=
    (HubEndpointCheck.cr_le_iff _ _).2 (by nlinarith)
  have hspec:=HubEndpointCheck.strip_spec (p:=p) (j:=2*p+r) hp (by omega) (by omega)
  have he : 2*p+r-2*p=r := by omega
  simp only [he] at hspec
  have hB:=hspec.2.1 α hα
  omega

theorem strip_beta_forbidden {p r t : ℕ} (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (ht : t<HubEndpointCheck.strip p (2*p+r)) (b : ℕ) (hb : b≤t) :
    0<(p:ℤ)*(r-p+1)-4*p*(b:ℤ)-(b:ℤ)*(b-1) := by
  by_cases h : b=0
  · subst b
    have hpI : (0:ℤ)<p := by positivity
    have hrI : (p:ℤ)≤r := by exact_mod_cast hr
    simp
    positivity
  · have hspec:=HubEndpointCheck.strip_spec (p:=p) (j:=2*p+r) hp (by omega) (by omega)
    have he : 2*p+r-2*p=r := by omega
    simp only [he] at hspec
    have hβ:=HubEndpointCheck.beta_spec hp hr'
    have hh:=hβ.2.2.2 b (by omega) (by omega)
    unfold HubEndpointCheck.B at hh
    push Not at hh
    linarith
theorem strip_t_small {p r t : ℕ} (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (ht : t<HubEndpointCheck.strip p (2*p+r)) : 4*t≤p-3 := by
  have hf:=strip_beta_forbidden hp hr hr' ht t le_rfl
  by_cases ht0 : t=0
  · omega
  · by_contra! h
    have hR : (r:ℤ)+3≤2*p := by exact_mod_cast (show r+3≤2*p by omega)
    have hD : (r:ℤ)-(p:ℤ)+1≤4*t := by
      zify [show 3≤p by omega] at h
      omega
    have hp0 : (0:ℤ)≤p := by positivity
    have ht1 : (1:ℤ)≤t := by exact_mod_cast (show 1≤t by omega)
    nlinarith [mul_nonneg hp0 (show 0≤4*(t:ℤ)-r+p-1 by omega),mul_nonneg (show 0≤(t:ℤ) by positivity) (show 0≤(t:ℤ)-1 by omega)]
#print axioms strip_selector_forbidden
#print axioms strip_beta_forbidden
#print axioms strip_t_small

theorem strip_caseI_hard {p r t q e β A C : ℕ}
    (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (ht : t<HubEndpointCheck.strip p (2*p+r))
    (hq : p≤q) (he : e+q=r+t)
    (hβ : 1≤β) (hBA : β≤A) (hC : 1≤C)
    (hs : A+C=e+1)
    (hI : (p:ℤ)*((r:ℤ)-q)+β≤2*(A:ℤ)*C)
    (hII : (p:ℤ)*(r-p+1)-4*p*(β:ℤ)-(β:ℤ)*(β-1)+2*β≤2*(A:ℤ)*C) : False := by
  let D:=r-p+1
  have hD : 1≤D := by dsimp [D]; omega
  have hDr : D+p-1=r := by dsimp [D]; omega
  have hDcast : (D:ℤ)=(r:ℤ)-p+1 := by dsimp [D]; push_cast [Nat.cast_sub hr]; rfl
  have hpI : (3:ℤ)≤p := by exact_mod_cast hp
  have hCI : (1:ℤ)≤C := by exact_mod_cast hC
  have hβI : (1:ℤ)≤β := by exact_mod_cast hβ
  have hAI : (β:ℤ)≤A := by exact_mod_cast hBA
  have hsI : (A:ℤ)+C=e+1 := by exact_mod_cast hs
  have heI : (e:ℤ)+q=r+t := by exact_mod_cast he
  by_cases hn : r≤q
  · have heT : e≤t := by omega
    have hf:=strip_beta_forbidden hp hr hr' ht e heT
    have hβe : β≤e := by omega
    let m:ℤ:=(e:ℤ)-β
    have hm0 : 0≤m := by dsimp [m]; omega
    have hE1 : (β:ℤ)≤e := by exact_mod_cast hβe
    have hAe : (A:ℤ)≤e := by omega
    have he1 : (1:ℤ)≤e := by omega
    have hce : (C:ℤ)-1≤m := by dsimp [m]; omega
    have hme : 2*(A:ℤ)*C-2*β≤2*m*e := by
      have h1:=mul_nonneg (show 0≤(A:ℤ)-β by omega) (show 0≤(e:ℤ)-1 by omega)
      have h2:=mul_nonneg (show 0≤(e:ℤ)-A by omega) (show 0≤(C:ℤ)-1 by omega)
      dsimp [m] at *
      have hmE : ((e:ℤ)-β)*e=((A:ℤ)-β)*e+(C-1)*e := by nlinarith only [congrArg (fun x:ℤ=>x*(e:ℤ)) hsI]
      nlinarith only [h1,h2,hmE]
    have hdiff : 0≤((e:ℤ)-β)*((e:ℤ)+β-1) := mul_nonneg (by omega) (by omega)
    have heP : (e:ℤ)≤2*p := by
      have hsmall:=strip_t_small hp hr hr' ht
      have hh : (4:ℤ)*t+3≤p := by exact_mod_cast (show 4*t+3≤p by omega)
      have heT' : (e:ℤ)≤t := by exact_mod_cast heT
      omega
    have h2:=mul_nonneg hm0 (show 0≤2*(p:ℤ)-e by omega)
    dsimp [m] at *
    nlinarith only [hII,hf,hdiff,hme,h2]
  · let n:=r-q
    have hnpos : 1≤n := by dsimp [n]; omega
    have hnD : n≤D-1 := by dsimp [n,D]; omega
    have hnI : (n:ℤ)=(r:ℤ)-q := by dsimp [n]; push_cast [Nat.cast_sub (by omega : q≤r)]; rfl
    have hnposI : (1:ℤ)≤n := by exact_mod_cast hnpos
    have hte : e=t+n := by dsimp [n]; omega
    have hteI : (e:ℤ)=t+n := by exact_mod_cast hte
    rw [←hnI] at hI
    by_cases hlarge : p≤2*A
    · have hA2 : (p:ℤ)≤2*A := by exact_mod_cast hlarge
      let M:=t+D
      have hsum : A+(C+(D-n))=M+1 := by dsimp [M]; omega
      have hProd:=stripG_prod (a:=A) (b:=C+(D-n)) (e:=M) (by omega)
      have hpD : p*D≤2*A*(C+(D-n)) := by
        have hd : n≤D := by omega
        have hDN : (D:ℤ)-(n:ℤ)≥0 := by
          have hdi : (n:ℤ)≤D := by exact_mod_cast hd
          omega
        have hmul:=mul_nonneg (show 0≤2*(A:ℤ)-p by omega) hDN
        zify [hd]
        nlinarith only [hI,hmul,hβI]
      have hα : p-1<p := by omega
      have hm : M+(p-1)≤r+t := by dsimp [M]; omega
      have hforb:=strip_selector_forbidden hp hr hr' ht (p-1) M hα hm
      have hEq : r-(p-1)=D := by dsimp [D]; omega
      rw [hEq] at hforb
      omega
    · have hA2 : 2*(A:ℤ)<p := by exact_mod_cast (show 2*A<p by omega)
      have hmul:=mul_pos (show 0<(p:ℤ)-2*A by omega) (show 0<(C:ℤ) by omega)
      have hnlt : (n:ℤ)<C := by
        by_contra! h
        have hh:=mul_nonneg (show 0≤(p:ℤ) by omega) (show 0≤(n:ℤ)-C by omega)
        nlinarith only [hI,hmul,hh,hβI]
      have hAt : (A:ℤ)≤t := by omega
      have hsmall:=strip_t_small hp hr hr' ht
      have hsmallI : 4*(t:ℤ)+3≤p := by exact_mod_cast (show 4*t+3≤p by omega)
      have hA4 : 4*(A:ℤ)≤p-3 := by omega
      have hm1:=mul_nonneg (show 0≤(p:ℤ)-3-4*A by omega) (show 0≤(C:ℤ) by omega)
      have hnHalf : 2*(n:ℤ)<C := by
        by_contra! h
        have hh:=mul_nonneg (show 0≤(p:ℤ) by omega) (show 0≤2*(n:ℤ)-C by omega)
        nlinarith only [hI,hm1,hh,hβI,hCI]
      let m:ℤ:=(C:ℤ)-1-n
      have hm2 : 2*m≥(C:ℤ)-1 := by dsimp [m]; omega
      have htM : (t:ℤ)≥β+m := by dsimp [m]; omega
      have hC3 : (3:ℤ)≤C := by omega
      have hdiff:=mul_nonneg (show 0≤(t:ℤ)-β by dsimp [m] at htM; omega) (show 0≤(t:ℤ)+β-1 by omega)
      have hmul1:=mul_nonneg (show 0≤(p:ℤ) by omega) (show 0≤(t:ℤ)-β-m by omega)
      have hmul2:=mul_nonneg (show 0≤(p:ℤ) by omega) (show 0≤2*m-C+1 by omega)
      have hmul3:=mul_nonneg (show 0≤(p:ℤ) by omega) (show 0≤(C:ℤ)-2 by omega)
      have hf:=strip_beta_forbidden hp hr hr' ht t le_rfl
      nlinarith only [hf,hII,hdiff,hmul1,hmul2,hmul3,hm1,hC3,hβI,hpI]
#print axioms strip_caseI_hard


theorem strip_s_upper {p r t : ℕ} (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (ht : t<HubEndpointCheck.strip p (2*p+r)) : r+t+1≤2*p-2 := by
  have hpr:=(strip_params hp hr hr' ht).1
  by_contra! h
  have hS : 2*p-1≤r+t+1 := by omega
  have h1:=Nat.mul_self_le_mul_self hS
  have h2:=Nat.mul_le_mul_left (2*p) hr'
  zify [show 1≤2*p by omega,show 3≤2*p by omega] at h1 h2 hpr
  nlinarith
#print axioms strip_s_upper

theorem strip_caseI_numeric {p r t q a c e : ℕ}
    (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (ht : t<HubEndpointCheck.strip p (2*p+r))
    (ha1 : 1≤a) (hsize : a+c=2*p+q) (he : e+q=r+t)
    (hL3 : p*(2*p+r)≤stripCentreL p a c+1+stripG e)
    (hL2 : p≤a → c<p → (p:ℤ)*(2*p+r)≤
      p*((a:ℤ)+c)-((c:ℤ)*(a-p)-(c:ℤ)*(c-1)+((a:ℤ)-1)*(p-c)-e)+(stripG e:ℤ))
    (hL1 : p≤c → ∃ A C : ℕ, (c:ℤ)-p≤A ∧ 1≤C ∧ A+C=e+1 ∧
      (p:ℤ)*(2*p+r)≤p*((a:ℤ)+c)-((c:ℤ)-p)-
        (if p≤a then max 0 ((c:ℤ)*(a-p)-(c:ℤ)*(c-1)-((a:ℤ)-1)*(c-p))
        else (c:ℤ)*(p-a)+max 0 (((a:ℤ)-1)*(c-p-a+2)))+2*(A:ℤ)*C) :
    False := by
  have hpI : (3:ℤ)≤p := by exact_mod_cast hp
  have haI : (1:ℤ)≤a := by exact_mod_cast ha1
  have hsI : (a:ℤ)+c=2*p+q := by exact_mod_cast hsize
  have heI : (e:ℤ)+q=r+t := by exact_mod_cast he
  have hrI : (r:ℤ)+3≤2*p := by exact_mod_cast (show r+3≤2*p by omega)
  have hsup:=strip_s_upper hp hr hr' ht
  by_cases hq : q<p
  · have hSel:=strip_selector_forbidden hp hr hr' ht q e hq (by omega)
    have hSelI : (stripG e:ℤ)<(p:ℤ)*((r:ℤ)-q) := by
      zify [show q≤r by omega] at hSel
      exact hSel
    by_cases hc : p≤c
    · obtain ⟨A,C,hB,hC,hAC,hL⟩:=hL1 hc
      have hprod:=stripG_prod (a:=A) (b:=C) (e:=e) (by omega)
      have hprodI : 2*(A:ℤ)*C≤stripG e := by exact_mod_cast hprod
      have hcI : (p:ℤ)≤c := by exact_mod_cast hc
      by_cases ha : p≤a
      · rw [ite_eq_left ha] at hL
        have hLoss : 0≤max (0:ℤ) ((c:ℤ)*(a-p)-(c:ℤ)*(c-1)-((a:ℤ)-1)*(c-p)) := le_max_left _ _
        nlinarith only [hL,hLoss,hprodI,hSelI,hsI,hcI]
      · rw [ite_eq_right ha] at hL
        have hLoss : 0≤(c:ℤ)*(p-a)+max 0 (((a:ℤ)-1)*(c-p-a+2)) := by
          have hh := le_max_left (0:ℤ) (((a:ℤ)-1)*(c-p-a+2))
          have haI' : (a:ℤ)≤p := by exact_mod_cast (show a≤p by omega)
          nlinarith [mul_nonneg (show 0≤(c:ℤ) by positivity) (show 0≤(p:ℤ)-a by omega)]
        nlinarith only [hL,hLoss,hprodI,hSelI,hsI,hcI]
    · have ha : p≤a := by omega
      have hc' : c≤p := by omega
      unfold stripCentreL at hL3
      rw [min_eq_left hc',min_eq_right ha,Nat.sub_eq_zero_of_le ha,zero_max] at hL3
      have hδ : 1≤p-c := by omega
      zify [hc'] at hL3 hδ
      have h4 : (4:ℤ)≤a := by exact_mod_cast (show 4≤a by omega)
      have hm:=mul_nonneg (show 0≤(a:ℤ)-2 by omega) (show 0≤(p:ℤ)-c-1 by omega)
      nlinarith only [hL3,hSelI,hsI,hm,hδ,h4]
  · have hqI : (p:ℤ)≤q := by exact_mod_cast (show p≤q by omega)
    have hSel:=strip_selector_forbidden hp hr hr' ht (p-1) e (by omega) (by omega)
    have hEq : r-(p-1)=r-p+1 := by omega
    rw [hEq] at hSel
    zify [hr] at hSel
    by_cases hc : p≤c
    · obtain ⟨A,C,hB,hC,hAC,hL⟩:=hL1 hc
      have hprod:=stripG_prod (a:=A) (b:=C) (e:=e) (by omega)
      have hprodI : 2*(A:ℤ)*C≤stripG e := by exact_mod_cast hprod
      have hcI : (p:ℤ)≤c := by exact_mod_cast hc
      by_cases ha : p≤a
      · rw [ite_eq_left ha] at hL
        by_cases hβ : c=p
        · subst c
          have hLoss:=le_max_right (0:ℤ) ((p:ℤ)*(a-p)-(p:ℤ)*(p-1)-((a:ℤ)-1)*(p-p))
          have hS := congrArg (fun v:ℤ=>v*(p:ℤ)) hsI
          nlinarith only [hL,hLoss,hprodI,hSel,hS]
        · let β:=c-p
          have hβ1 : 1≤β := by dsimp [β]; omega
          have hβCast : (β:ℤ)=(c:ℤ)-p := by dsimp [β]; rw [Nat.cast_sub hc]
          have hβA : β≤A := by rw [←hβCast] at hB; exact_mod_cast hB
          have hLoss1:=le_max_left (0:ℤ) ((c:ℤ)*(a-p)-(c:ℤ)*(c-1)-((a:ℤ)-1)*(c-p))
          have hLoss2:=le_max_right (0:ℤ) ((c:ℤ)*(a-p)-(c:ℤ)*(c-1)-((a:ℤ)-1)*(c-p))
          have hS := congrArg (fun v:ℤ=>v*(p:ℤ)) hsI
          have hI : (p:ℤ)*((r:ℤ)-q)+β≤2*(A:ℤ)*C := by nlinarith only [hL,hLoss1,hS,hβCast]
          have hII : (p:ℤ)*(r-p+1)-4*p*(β:ℤ)-(β:ℤ)*(β-1)+2*β≤2*(A:ℤ)*C := by
            rw [hβCast]
            have hS2 := congrArg (fun v:ℤ=>v*(c:ℤ)) hsI
            have hS3 := congrArg (fun v:ℤ=>v*(p:ℤ)) hsI
            nlinarith only [hL,hLoss2,hS2,hS3]
          exact strip_caseI_hard hp hr hr' ht (by omega) he hβ1 hβA hC hAC hI hII
      · rw [ite_eq_right ha] at hL
        let δ:ℤ:=(p:ℤ)-a
        have hδ : 1≤δ := by
          dsimp [δ]
          have ha' : (a:ℤ)<p := by exact_mod_cast (show a<p by omega)
          omega
        have hδp : δ≤(p:ℤ)-1 := by dsimp [δ]; omega
        have hLoss:=le_max_right (0:ℤ) (((a:ℤ)-1)*(c-p-a+2))
        have hmul:=mul_nonneg (show 0≤δ by omega) (show 0≤(p:ℤ)-1-δ by omega)
        have hmul2:=mul_nonneg (show 0≤δ by omega) (show 0≤(p:ℤ)-1 by omega)
        dsimp [δ] at *
        have hS1:=congrArg (fun v:ℤ=>v*(p:ℤ)) hsI
        have hS2:=congrArg (fun v:ℤ=>v*(a:ℤ)) hsI
        nlinarith only [hL,hLoss,hprodI,hSel,hmul,hmul2,hS1,hS2,hpI,hδ]
    · have ha : p≤a := by omega
      have hL:=hL2 ha (by omega)
      have hδ : (1:ℤ)≤p-c := by
        have hcI : (c:ℤ)<p := by exact_mod_cast (show c<p by omega)
        omega
      have heP : (e:ℤ)+3≤p := by exact_mod_cast (show e+3≤p by omega)
      have hm:=mul_nonneg (show 0≤(p:ℤ)-c-1 by omega) (show 0≤3*(p:ℤ)-2 by omega)
      have hm2:=mul_nonneg (show 0≤(p:ℤ)-c by omega) (show 0≤(c:ℤ) by positivity)
      have hS1:=congrArg (fun v:ℤ=>v*(p:ℤ)) hsI
      have hS2:=congrArg (fun v:ℤ=>v*(c:ℤ)) hsI
      nlinarith only [hL,hSel,hS1,hS2,hm,hm2,heP,hpI]
#print axioms strip_caseI_numeric

end WindowStructure
