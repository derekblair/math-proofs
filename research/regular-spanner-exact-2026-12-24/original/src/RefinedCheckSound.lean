import RefinedCheckBase
import Mathlib.Tactic
namespace RefinedCheck
theorem mem_degs {M k : ℕ} (h1 : 1≤k) (hM : k≤M) : k∈degs M := by
  unfold degs
  apply List.mem_range'_1.2
  omega
theorem minOK_sound {D L : ℕ} {A C den : ℤ} {ks : List ℕ}
    (h : minOK D L A C den ks=true) {t e : ℕ}
    (ht1 : 1≤t) (htM : t≤max D L) (he1 : 1≤e) (heM : e≤max D L) (hte : t≤e) :
    1≤choice ks t ∧ choice ks t≤max D L ∧
      fnum D L A C den (choice ks t)*e≤fnum D L A C den e*(choice ks t) := by
  unfold minOK at h
  have H := List.all_eq_true.mp h t (mem_degs ht1 htM)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at H
  have hh := List.all_eq_true.mp H.2 e (mem_degs he1 heM)
  simp [hte] at hh
  exact ⟨H.1.1,H.1.2,hh⟩
theorem pairOK_sound {D L N : ℕ} {A C den : ℤ} {ks : List ℕ}
    (h : pairOK D L N A C den ks=true) {a b : ℕ}
    (ha1 : 1≤a) (haM : a≤max D L) (hb1 : 1≤b) (hbM : b≤max D L)
    (hab : N≤a+b) :
    (C-2*den)*a*b≤fnum D L A C den a*b+fnum D L A C den b*a := by
  unfold pairOK at h
  have H := List.all_eq_true.mp (List.all_eq_true.mp h a (mem_degs ha1 haM)) b (mem_degs hb1 hbM)
  simp only [Bool.and_eq_true] at H
  simpa [hab] using H.1
theorem pairOK_third {D L N : ℕ} {A C den : ℤ} {ks : List ℕ}
    (h : pairOK D L N A C den ks=true) {a b : ℕ}
    (ha1 : 1≤a) (haM : a≤max D L) (hb1 : 1≤b) (hbM : b≤max D L)
    (ht : max 1 (N-a-b)≤max D L) :
    let k:=choice ks (max 1 (N-a-b))
    (C-3*den)*a*b*k≤fnum D L A C den a*b*k+fnum D L A C den b*a*k+fnum D L A C den k*a*b := by
  unfold pairOK at h
  have H := List.all_eq_true.mp (List.all_eq_true.mp h a (mem_degs ha1 haM)) b (mem_degs hb1 hbM)
  simp only [Bool.and_eq_true] at H
  simpa [ht] using H.2
theorem tripleOK_sound {D L N : ℕ} {A C den : ℤ} {ks : List ℕ}
    (hm : minOK D L A C den ks=true) (h : pairOK D L N A C den ks=true) {a b e : ℕ}
    (ha1 : 1≤a) (haM : a≤max D L) (hb1 : 1≤b) (hbM : b≤max D L)
    (he1 : 1≤e) (heM : e≤max D L) (habe : N≤a+b+e) :
    (C-3*den)*a*b*e≤fnum D L A C den a*b*e+fnum D L A C den b*a*e+fnum D L A C den e*a*b := by
  let t:=max 1 (N-a-b)
  have hte : t≤e := by dsimp [t]; omega
  have htM : t≤max D L := le_trans hte heM
  have hm' := minOK_sound hm (show 1≤t by dsimp [t]; omega) htM he1 heM hte
  have hp := pairOK_third h ha1 haM hb1 hbM htM
  dsimp only at hp
  let k:=choice ks t
  change 1≤k ∧ k≤max D L ∧ fnum D L A C den k*e≤fnum D L A C den e*k at hm'
  change (C-3*den)*a*b*k≤fnum D L A C den a*b*k+fnum D L A C den b*a*k+fnum D L A C den k*a*b at hp
  have hk : 0<(k:ℤ) := by exact_mod_cast hm'.1
  have ha : 0≤(a:ℤ) := by positivity
  have hb : 0≤(b:ℤ) := by positivity
  have he : 0≤(e:ℤ) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hp he
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm'.2.2 ha) hb
  apply le_of_mul_le_mul_right _ hk
  nlinarith only [h1,h2]
#print axioms minOK_sound
#print axioms pairOK_sound
#print axioms pairOK_third
#print axioms tripleOK_sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem first : valid 4 4 1 1 4000000 635000160 160000000 [1,2,2,3,4]=true := by decide +kernel
#print axioms first
end RefinedCheck
