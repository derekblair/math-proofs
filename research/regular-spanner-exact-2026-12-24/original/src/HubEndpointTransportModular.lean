import HubEndpointCheck
import Mathlib.Tactic
namespace HubEndpointCheck
theorem low_sound {d p r : ℕ} (hp : p≤d+1) (h1 : 1≤r)
    (hcond : p*(d+1-p)≤r*(2*p+r-1)) : low d p≤r := by
  have hj : (d+1-p)+p=d+1 := Nat.sub_add_cancel hp
  have hr : (2*p+r-1)+1=2*p+r := Nat.sub_add_cancel (by omega)
  have ha := congrArg (fun x : ℕ => p*x) hj
  have hb := congrArg (fun x : ℕ => r*x) hr
  have hsq : p*(d+1)<(p+r)*(p+r) := by
    simp only [Nat.mul_add,Nat.mul_one] at ha hb
    nlinarith only [ha,hb,hcond,h1]
  have hs : (p*(d+1)).sqrt < p+r := by
    by_contra! hn
    exact (not_le_of_gt hsq) (Nat.le_sqrt.mp hn)
  unfold low
  omega
#print axioms low_sound

theorem good_spec {d p s r : ℕ} (h : good d p s r=true) :
    let N:=d+p-1
    let D:=max s (p+r-1)
    4≤N-D ∧ 8≤D ∧
      4*(N:ℝ)*d < (2*(d:ℝ)-2*s-p+r+4)*(((N:ℝ)-D)*D+N) := by
  unfold good at h
  simp only [decide_eq_true_eq] at h
  dsimp only
  obtain ⟨hT,hD,hI⟩ := h
  refine ⟨hT,hD,?_⟩
  have hDN : max s (p+r-1)≤d+p-1 := by omega
  have hR : 4*((d+p-1:ℕ):ℝ)*d <
      (2*(d:ℝ)-2*s-p+r+4)*(((d+p-1-max s (p+r-1):ℕ):ℝ)*max s (p+r-1)+(d+p-1:ℕ)) := by
    exact_mod_cast hI
  rw [Nat.cast_sub hDN] at hR
  exact hR
theorem good_of_spec {d p s r : ℕ}
    (hT : 4≤d+p-1-max s (p+r-1))
    (hD : 8≤max s (p+r-1))
    (h : 4*((d+p-1:ℕ):ℝ)*d <
      (2*(d:ℝ)-2*s-p+r+4)*((((d+p-1:ℕ):ℝ)-max s (p+r-1))*max s (p+r-1)+(d+p-1:ℕ))) :
    good d p s r=true := by
  unfold good
  simp only [decide_eq_true_eq]
  refine ⟨hT,hD,?_⟩
  have hDN : max s (p+r-1)≤d+p-1 := by omega
  rw [←Nat.cast_sub hDN] at h
  exact_mod_cast h
#print axioms good_spec
#print axioms good_of_spec
end HubEndpointCheck
namespace HubRoster
theorem cross_gt {a b c d K : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (hK : 0<K)
    (h0 : K<a*c) (h1 : K<b*d) : 2*K<a*d+b*c := by
  have hP : K*K<(a*d)*(b*c) := by
    calc
      _ < (a*c)*K := mul_lt_mul_of_pos_right h0 hK
      _ < (a*c)*(b*d) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = _ := by ring
  by_contra! hn
  have hp : 0≤a*d+b*c := by positivity
  have hs := mul_nonneg (sub_nonneg.mpr hn) (show 0≤2*K+(a*d+b*c) by linarith)
  nlinarith only [hs,hP,sq_nonneg (a*d-b*c)]
theorem interpolate_gt {a b c d K t : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (hK : 0<K)
    (h0 : K<a*c) (h1 : K<b*d) (ht : 0≤t) (ht1 : t≤1) :
    K<((1-t)*a+t*b)*((1-t)*c+t*d) := by
  by_cases hz : t=0
  · simpa [hz] using h0
  by_cases ho : t=1
  · simpa [ho] using h1
  have ht0 : 0<t := lt_of_le_of_ne ht (Ne.symm hz)
  have hw : 0<1-t := by linarith [lt_of_le_of_ne ht1 ho]
  have hcross := cross_gt ha hb hc hd hK h0 h1
  have hA := mul_lt_mul_of_pos_left h0 (show 0<(1-t)^2 by positivity)
  have hB := mul_lt_mul_of_pos_left h1 (show 0<t^2 by positivity)
  have hC := mul_lt_mul_of_pos_left hcross (show 0<(1-t)*t by positivity)
  nlinarith only [hA,hB,hC]
def X (d p s ρ : ℝ) := 2*d-2*s-p+ρ+4
def Q (d p N ρ : ℝ) := (d-ρ)*(p+ρ-1)+N
theorem high_interval {d p s N l r ρ K : ℝ}
    (hl : l≤ρ) (hr : ρ≤r) (hK : 0<K)
    (hxl : 0<X d p s l) (hxr : 0<X d p s r)
    (hql : 0<Q d p N l) (hqr : 0<Q d p N r)
    (h0 : K<X d p s l*Q d p N l) (h1 : K<X d p s r*Q d p N r) :
    K<X d p s ρ*Q d p N ρ := by
  by_cases he : l=r
  · have hρ : ρ=l := by linarith
    simpa [hρ] using h0
  let t := (ρ-l)/(r-l)
  have hp : 0<r-l := by linarith [lt_of_le_of_ne (le_trans hl hr) he]
  have ht : 0≤t := div_nonneg (by linarith) hp.le
  have ht1 : t≤1 := (div_le_iff₀ hp).2 (by linarith)
  have htR : ρ=(1-t)*l+t*r := by
    have h := (div_mul_cancel₀ (ρ-l) hp.ne' : (ρ-l)/(r-l)*(r-l)=ρ-l)
    change t*(r-l)=ρ-l at h
    nlinarith only [h]
  have hx : X d p s ρ=(1-t)*X d p s l+t*X d p s r := by
    rw [htR]
    unfold X
    ring
  have hq : (1-t)*Q d p N l+t*Q d p N r≤Q d p N ρ := by
    rw [htR]
    unfold Q
    have hn : 0≤t*(1-t)*(r-l)^2 := by positivity
    nlinarith only [hn]
  have hpos : 0≤X d p s ρ := by
    rw [hx]
    positivity
  have hh := interpolate_gt hxl hxr hql hqr hK h0 h1 ht ht1
  rw [←hx] at hh
  exact lt_of_lt_of_le hh (mul_le_mul_of_nonneg_left hq hpos)
theorem low_interval {d p s N Δ T l ρ K : ℝ}
    (hl : l≤ρ) (hQ : 0≤T*Δ+N) (h0 : K<X d p s l*(T*Δ+N)) :
    K<X d p s ρ*(T*Δ+N) := by
  apply lt_of_lt_of_le h0
  apply mul_le_mul_of_nonneg_right _ hQ
  unfold X
  linarith
#print axioms cross_gt
#print axioms interpolate_gt
#print axioms high_interval
#print axioms low_interval
end HubRoster

namespace HubEndpointCheck
open HubRoster
theorem low_transfer {d p s l ρ : ℕ} (hl : l≤ρ) (hd : p+ρ-1≤s)
    (h : good d p s l=true) : good d p s ρ=true := by
  have hdl : p+l-1≤s := by omega
  have h0 := good_spec h
  dsimp only at h0
  rw [max_eq_left hdl] at h0
  apply good_of_spec
  · rw [max_eq_left hd]; exact h0.1
  · rw [max_eq_left hd]; exact h0.2.1
  · rw [max_eq_left hd]
    exact low_interval (show (l:ℝ)≤ρ by exact_mod_cast hl) (by
      have ht : 0≤((d+p-1:ℕ):ℝ)-s := by exact sub_nonneg.mpr (by exact_mod_cast (show s≤d+p-1 by omega))
      positivity) h0.2.2
theorem high_transfer {d p s l r ρ : ℕ} (hp : 2≤p) (hd : 1≤d)
    (hl : l≤ρ) (hr : ρ≤r) (hs : s≤p+l-1)
    (h0 : good d p s l=true) (h1 : good d p s r=true) :
    good d p s ρ=true := by
  have H0 := good_spec h0
  have H1 := good_spec h1
  dsimp only at H0 H1
  have hsr : s≤p+r-1 := by omega
  have hsρ : s≤p+ρ-1 := by omega
  rw [max_eq_right hs] at H0
  rw [max_eq_right hsr] at H1
  have ht : r+4≤d := by omega
  have hρ : ρ+4≤d := by omega
  apply good_of_spec
  · rw [max_eq_right hsρ]; omega
  · rw [max_eq_right hsρ]; omega
  · rw [max_eq_right hsρ]
    have hN : ((d+p-1:ℕ):ℝ)=(d:ℝ)+p-1 := by push_cast [Nat.cast_sub (show 1≤d+p by omega)]; ring
    have D_cast (x : ℕ) : ((p+x-1:ℕ):ℝ)=(p:ℝ)+x-1 := by push_cast [Nat.cast_sub (show 1≤p+x by omega)]; ring
    have q_cast (x : ℕ) :
      (((d+p-1:ℕ):ℝ)-(p+x-1:ℕ))*(p+x-1:ℕ)+(d+p-1:ℕ)=Q d p (d+p-1:ℕ) x := by
      rw [hN,D_cast]
      unfold Q
      ring
    rw [q_cast] at H0 H1 ⊢
    have hK : 0<4*((d+p-1:ℕ):ℝ)*d := by
      have : 0<(d:ℝ) := by exact_mod_cast hd
      have : 0<((d+p-1:ℕ):ℝ) := by exact_mod_cast (show 0<d+p-1 by omega)
      positivity
    have hQl : 0<Q d p (d+p-1:ℕ) l := by
      unfold Q
      have hdlR : 0≤(d:ℝ)-l := by exact sub_nonneg.mpr (by exact_mod_cast (show l≤d by omega))
      have hpR : (2:ℝ)≤p := by exact_mod_cast hp
      have hlR : 0≤(l:ℝ) := by positivity
      have hplR : 0≤(p:ℝ)+l-1 := by linarith
      have hnR : 0<((d+p-1:ℕ):ℝ) := by exact_mod_cast (show 0<d+p-1 by omega)
      positivity
    have hQr : 0<Q d p (d+p-1:ℕ) r := by
      unfold Q
      have hdrR : 0≤(d:ℝ)-r := by exact sub_nonneg.mpr (by exact_mod_cast (show r≤d by omega))
      have hpR : (2:ℝ)≤p := by exact_mod_cast hp
      have hrR : 0≤(r:ℝ) := by positivity
      have hprR : 0≤(p:ℝ)+r-1 := by linarith
      have hnR : 0<((d+p-1:ℕ):ℝ) := by exact_mod_cast (show 0<d+p-1 by omega)
      positivity
    have hXL : 0<X d p s l := by
      change 0<2*(d:ℝ)-2*s-p+l+4
      by_contra! h
      have hh := mul_nonpos_of_nonpos_of_nonneg h hQl.le
      linarith [H0.2.2]
    have hXR : 0<X d p s r := by
      change 0<2*(d:ℝ)-2*s-p+r+4
      by_contra! h
      have hh := mul_nonpos_of_nonpos_of_nonneg h hQr.le
      linarith [H1.2.2]
    exact high_interval (show (l:ℝ)≤ρ by exact_mod_cast hl) (show (ρ:ℝ)≤r by exact_mod_cast hr)
      hK hXL hXR hQl hQr H0.2.2 H1.2.2
#print axioms low_transfer
#print axioms high_transfer

theorem pair_sound {d p ρ : ℕ} (hd : 1≤d) (hp : 2≤p) (hpd : p≤d)
    (hpar : (d*p)%2=0) (hρ : 1≤ρ) (hr : ρ<sFor d p)
    (hcond : p*(d+1-p)≤ρ*(2*p+ρ-1)) (hc : pairCheck d p=true) :
    good d p (sFor d p) ρ=true := by
  have hl := low_sound (show p≤d+1 by omega) hρ hcond
  have hr' : ρ≤sFor d p-1 := by omega
  unfold pairCheck at hc
  simp only [hpar,Nat.zero_ne_one,ite_false,Bool.and_eq_true] at hc
  by_cases H : ρ≤sFor d p+1-p
  · have hll : low d p≤min (sFor d p-1) (sFor d p+1-p) := le_min (by omega) (by omega)
    have hh : good d p (sFor d p) (low d p)=true := by simpa [hll] using hc.1
    apply low_transfer hl _ hh
    omega
  · have hh : max (low d p) (sFor d p+1-p+1)≤ρ := max_le hl (by omega)
    have hhl : max (low d p) (sFor d p+1-p+1)≤sFor d p-1 := le_trans hh hr'
    have eg : good d p (sFor d p) (max (low d p) (sFor d p+1-p+1))=true ∧
        good d p (sFor d p) (sFor d p-1)=true := by simpa [hhl] using hc.2
    have hss : sFor d p≤p+max (low d p) (sFor d p+1-p+1)-1 := by
      have hle := le_max_right (low d p) (sFor d p+1-p+1)
      omega
    exact high_transfer hp hd hh hr' hss eg.1 eg.2
theorem row_sound {d p : ℕ} (hp : 2≤p) (hpd : p≤d) (h : row d=true) : pairCheck d p=true := by
  apply (List.all_eq_true.mp h)
  apply List.mem_range'_1.2
  omega
theorem rows_sound {l h d : ℕ} (hl : l≤d) (hd : d≤h) (hs : rows l h=true) : row d=true := by
  apply (List.all_eq_true.mp hs)
  apply List.mem_range'_1.2
  omega
#print axioms pair_sound
#print axioms row_sound
#print axioms rows_sound

theorem rows_append {l m h : ℕ} (hl : l≤m) (hm : m<h) :
    rows l h=(rows l m && rows (m+1) h) := by
  unfold rows
  have h1 : h+1-l=(m+1-l)+(h+1-(m+1)) := by omega
  have h2 : l+(m+1-l)=m+1 := by omega
  rw [h1,← List.range'_append_1,List.all_append,h2]
#print axioms rows_append
end HubEndpointCheck
