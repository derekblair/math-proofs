import StripMultiBounds
open Finset
namespace WindowStructure
theorem stripMulti_component_scaled {ι : Type*} [DecidableEq ι]
    (C : Finset ι) (n P : ι → ℕ) {p s : ℕ}
    (hp : 1≤p) (hs : 1≤s)
    (hn : ∀ i∈C, 1≤n i) (hP : ∀ i∈C, P i≤p)
    (hsum : ∑ i∈C,n i=s) (hPsum : ∑ i∈C,P i≤2*p) :
    (2*p-1)*(∑ i∈C,n i*min (P i) (s-n i))≤2*p*p*(s-1) := by
  let F:=∑ i∈C,n i*min (P i) (s-n i)
  change (2*p-1)*F≤2*p*p*(s-1)
  have hF : F≤p*s := by
    rw [←hsum,mul_sum]
    exact sum_le_sum (fun i hi=>by rw [mul_comm p]; exact Nat.mul_le_mul_left _ ((min_le_left _ _).trans (hP i hi)))
  have hnle : ∀ i∈C,n i≤s := by
    intro i hi
    rw [←hsum]
    exact single_le_sum (fun _ _=>Nat.zero_le _) hi
  by_cases hlarge : 2*p≤s
  · have hh := Nat.mul_le_mul_left (2*p-1) hF
    zify [show 1≤2*p by omega,hs] at *
    have hmul:=mul_nonneg (show 0≤(p:ℤ) by positivity) (show 0≤(s:ℤ)-2*p by omega)
    nlinarith only [hh,hmul]
  by_cases hcard : 3≤C.card
  · have hlocal : ∀ i∈C,n i*min (P i) (s-n i)+p≤p*n i+P i := by
      intro i hi
      have h:=Nat.mul_le_mul_left (n i) (min_le_left (P i) (s-n i))
      have hh:=Nat.mul_le_mul_left (n i-1) (hP i hi)
      zify [hn i hi] at h hh ⊢
      nlinarith only [h,hh]
    have hsumLocal:=sum_le_sum hlocal
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,hsum] at hsumLocal
    simp only [sum_const,nsmul_eq_mul] at hsumLocal
    have hc:=Nat.mul_le_mul_right p hcard
    have hlow : F+p≤p*s := by
      change F+C.card*p≤p*s+∑ i∈C,P i at hsumLocal
      have hc' : p*3≤p*C.card := Nat.mul_le_mul_left p hcard
      rw [mul_comm p 3,mul_comm p C.card] at hc'
      omega
    have h:=Nat.mul_le_mul_left (2*p-1) hlow
    zify [show 1≤2*p by omega,hs] at *
    nlinarith only [h,show (0:ℤ)≤(p:ℤ)*s-p by nlinarith]
  · have hcard' : C.card≤2 := by omega
    have hsq : 2*F≤s*s := by
      rcases (show C.card=0 ∨ C.card=1 ∨ C.card=2 by omega) with hc|hc|hc
      · have he:=card_eq_zero.mp hc
        simp [F,he]
      · obtain ⟨a,rfl⟩:=card_eq_one.mp hc
        simp at hsum
        simp [F,hsum]
      · obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp hc
        simp [hab] at hsum
        have ha:=Nat.mul_le_mul_left (n a) (min_le_right (P a) (s-n a))
        have hb:=Nat.mul_le_mul_left (n b) (min_le_right (P b) (s-n b))
        have hsa : s-n a=n b := by omega
        have hsb : s-n b=n a := by omega
        rw [hsa] at ha
        rw [hsb] at hb
        simp [F,hab]
        zify [hsa,hsb] at *
        nlinarith only [ha,hb,hsum,sq_nonneg ((n a:ℤ)-n b)]
    by_cases hs1 : s=1
    · rw [hs1] at hsq ⊢; have : F=0 := by omega
      simp [this]
    · have hs2:2≤s := by omega
      have hsmall: s≤2*p := by omega
      have hshort : F+2*p-s≤p*s := by
        have hz:=mul_nonneg (show 0≤(s:ℤ)-2 by omega) (show 0≤2*(p:ℤ)-s by omega)
        zify [show s≤F+2*p by omega] at *
        nlinarith only [hsq,hz]
      have hshort' : F+(2*p-s)≤p*s := by omega
      have hm:=Nat.mul_le_mul_left (2*p-1) hshort'
      zify [hsmall,show 1≤2*p by omega,hs] at hm ⊢
      have hz:=mul_nonneg (show 0≤(p:ℤ)-1 by omega) (show 0≤2*(p:ℤ)-s by omega)
      nlinarith only [hm,hz]
#print axioms stripMulti_component_scaled
theorem stripMulti_component_basic {ι : Type*} [DecidableEq ι]
    (C : Finset ι) (n P : ι → ℕ) {p s : ℕ}
    (hs : 1≤s) (hn : ∀ i∈C,1≤n i)
    (hP : ∀ i∈C,P i≤p) (hsum : ∑ i∈C,n i=s) :
    (∑ i∈C,n i*min (P i) (s-n i))≤p*s ∧
    (∑ i∈C,n i*min (P i) (s-n i))≤s*(s-1) := by
  constructor
  · rw [←hsum,mul_sum]
    exact sum_le_sum (fun i hi=>by rw [mul_comm p]; exact Nat.mul_le_mul_left _ ((min_le_left _ _).trans (hP i hi)))
  · calc
      _ ≤ ∑ i∈C,n i*(s-1) := by
        apply sum_le_sum
        intro i hi
        exact Nat.mul_le_mul_left _ ((min_le_right _ _).trans (by have := hn i hi; omega))
      _ = s*(s-1) := by rw [←sum_mul,hsum]
theorem stripMulti_component_pair_square {a b w q s f : ℕ}
    (hs:s=a+b+w) (hf:f≤a*(s-a)+b*(s-b)+w*q) :
    f≤(s*s+q*q)/2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<2)).2
  have ha:a≤s := by omega
  have hb:b≤s := by omega
  zify [ha,hb] at *
  nlinarith only [hf,hs,sq_nonneg ((a:ℤ)-b),sq_nonneg ((w:ℤ)-q)]
#print axioms stripMulti_component_basic
#print axioms stripMulti_component_pair_square
theorem stripMulti_component_supply {ι : Type*} [DecidableEq ι]
    (C : Finset ι) (n P : ι → ℕ) {p q s : ℕ} {a b : ι}
    (hp : 1≤p) (hs : 1≤s) (ha : a∈C) (hb : b∈C) (hab : a≠b)
    (hP : ∀ i∈C,P i≤p) (hPsum : ∑ i∈C,P i≤2*p)
    (hother : ∀ i∈C,i≠a→i≠b→P i≤q)
    (hsum : ∑ i∈C,n i=s) :
    (∑ i∈C,n i*min (P i) (s-n i))≤stripMultiU p q s := by
  let D:=C.filter (fun i=>0<n i)
  have hDC : D⊆C := filter_subset _ _
  have hDs : ∑ i∈D,n i=s := by
    rw [←hsum]
    apply sum_subset hDC
    intro i hi hn
    have hh : ¬ 0<n i := by
      intro h; exact hn (mem_filter.mpr ⟨hi,h⟩)
    omega
  have hDP : ∑ i∈D,P i≤2*p :=
    (sum_le_sum_of_subset_of_nonneg hDC (fun _ _ _=>Nat.zero_le _)).trans hPsum
  have hn : ∀ i∈D,1≤n i := fun i hi=> (mem_filter.mp hi).2
  have hPD : ∀ i∈D,P i≤p := fun i hi=>hP i (hDC hi)
  have heq : ∑ i∈D,n i*min (P i) (s-n i)=∑ i∈C,n i*min (P i) (s-n i) := by
    apply sum_subset hDC
    intro i hi hni
    have hh : n i=0 := by
      by_contra! he
      exact hni (mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero he⟩)
    simp [hh]
  have hscaled := stripMulti_component_scaled D n P hp hs hn hPD hDs hDP
  have hbasic := stripMulti_component_basic D n P hs hn hPD hDs
  rw [heq] at hscaled hbasic
  let W:=(C.erase a).erase b
  have hb' : b∈C.erase a := mem_erase.mpr ⟨Ne.symm hab,hb⟩
  have hW : s=n a+n b+∑ i∈W,n i := by
    have h1 := sum_erase_add C n ha
    have h2 := sum_erase_add (C.erase a) n hb'
    change (∑ i∈W,n i)+n b=∑ i∈C.erase a,n i at h2
    omega
  let g:=fun i=>n i*min (P i) (s-n i)
  have hg : ∑ i∈C,g i=g a+g b+∑ i∈W,g i := by
    have h1 := sum_erase_add C g ha
    have h2 := sum_erase_add (C.erase a) g hb'
    change (∑ i∈W,g i)+g b=∑ i∈C.erase a,g i at h2
    omega
  have hw : ∑ i∈W,g i ≤ (∑ i∈W,n i)*q := by
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have hi' := mem_erase.mp hi
    have hi'' := mem_erase.mp hi'.2
    exact Nat.mul_le_mul_left _ ((min_le_left _ _).trans (hother i hi''.2 hi''.1 hi'.1))
  have hga : g a≤n a*(s-n a) := Nat.mul_le_mul_left _ (min_le_right _ _)
  have hgb : g b≤n b*(s-n b) := Nat.mul_le_mul_left _ (min_le_right _ _)
  have hpair : (∑ i∈C,g i)≤n a*(s-n a)+n b*(s-n b)+(∑ i∈W,n i)*q := by omega
  have hsq := stripMulti_component_pair_square hW hpair
  unfold stripMultiU
  apply le_min
  · apply (Nat.le_div_iff_mul_le (by omega : 0<2*p-1)).2
    simpa [mul_comm (2*p-1)] using hscaled
  · exact le_min hbasic.1 (le_min hbasic.2 hsq)
#print axioms stripMulti_component_supply
end WindowStructure
