import SharpKLInwardFiniteBand

namespace SharpKL
open Real Set

def inwardFiniteAtomLo (m P Q : ℕ) : ℕ :=
  if 2*P≤m*Q then roundScoreLo18 (scoreBounds48 m m P (m*Q)).1
  else roundScoreLo18 ((m*(logDirected48 2 1 1).1:ℕ):Int)

def inwardFiniteAtom18 (m M P₀ P₁ Q A₀ A₁ : ℕ) : ℕ :=
  bandCap18 (A₀*inwardFiniteAtomLo m P₁ Q)
    (A₁*roundScoreHi18 (scoreBounds48 M M P₀ (M*Q)).2)

theorem inwardFiniteAtom18_sound {m M n P₀ P₁ Q A₀ A₁ : ℕ} {p a : ℝ}
    (hm₀ : 0<m) (hm : m≤n) (hM : n≤M) (hN : M≤2^129) (hS : M*Q≤2^129)
    (hP₀ : 0<P₀) (hP₁ : 0<P₁) (hQ : 0<Q)
    (hp : 0<p) (hp' : p≤1/2)
    (hq : (n:ℝ)*p∈Icc ((P₀:ℝ)/(Q:ℝ)) ((P₁:ℝ)/(Q:ℝ)))
    (ha : a∈Icc ((A₀:ℝ)/(tiltScale17:ℝ)) ((A₁:ℝ)/(tiltScale17:ℝ))) :
    gatedKernel n n p a≤(inwardFiniteAtom18 m M P₀ P₁ Q A₀ A₁:ℝ)/(capScale18:ℝ) := by
  have hNr : (0:ℝ)<n := by exact_mod_cast (hm₀.trans_le hm)
  have hMr : (0:ℝ)<M := by exact_mod_cast (hm₀.trans_le (hm.trans hM))
  have hmR : (0:ℝ)<m := by exact_mod_cast hm₀
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have ha₀ : 0≤a := (by positivity : 0≤(A₀:ℝ)/(tiltScale17:ℝ)).trans ha.1
  have hp₁ : p<1 := by linarith only [hp']
  have hGate : (n:ℝ)*p<(n:ℝ) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hp₁ hNr
  have hz := binScore_nonneg_signed (hm₀.trans_le hm) (le_refl n) hp hp₁ hGate.le
  have h := inward_finite_atom_rect hm₀ hm hM hp hp' (by positivity) hq
  dsimp only at h
  have hM' : P₀<M*Q := by
    have hh : (P₀:ℝ)/(Q:ℝ)<(M:ℝ) := (hq.1.trans_lt hGate).trans_le (by exact_mod_cast hM)
    exact_mod_cast ((div_lt_iff₀ hQr).1 hh)
  have hP₀p : 0<(P₀:ℝ)/((M:ℝ)*(Q:ℝ)) := by positivity
  have hP₀p' : (P₀:ℝ)/((M:ℝ)*(Q:ℝ))<1 := (div_lt_one (by positivity)).2 (by exact_mod_cast hM')
  have hNon := binScore_nonneg_signed (hm₀.trans_le (hm.trans hM)) (le_refl M) hP₀p hP₀p'
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hP₀p'.le hMr.le)
  have hs := (finite_score_ticks_sound (le_refl M) hN hP₀ hM' hS hNon).2
  have hGone {l P : ℕ} (hl : 0<l) (hP : 0<P) (hD : P<l*Q) :
      binScore l l ((P:ℝ)/((l:ℝ)*(Q:ℝ)))=(l:ℝ)*log ((l:ℝ)/((P:ℝ)/(Q:ℝ))) := by
    have hlR : (0:ℝ)<l := by exact_mod_cast hl
    have hpR : (0:ℝ)<(P:ℝ)/((l:ℝ)*(Q:ℝ)) := by positivity
    have hpp : (P:ℝ)/((l:ℝ)*(Q:ℝ))<1 := (div_lt_one (by positivity)).2 (by exact_mod_cast hD)
    have hE := binScore_intensity_form hl hl (le_refl l) hpR hpp
    simp only [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero] at hE
    rw [hE]
    congr 1
    congr 1
    field_simp [hlR.ne',hQr.ne']
  rw [hGone (hm₀.trans_le (hm.trans hM)) hP₀ hM'] at hs
  unfold gatedKernel inwardFiniteAtom18
  rw [if_pos hGate]
  apply bandCap18_sound
  · rw [finite_tick_lift]
    unfold inwardFiniteAtomLo
    split
    · rename_i hb
      have hX : 2*((P₁:ℝ)/(Q:ℝ))≤m := by
        have hh : (2:ℝ)*(P₁:ℝ)≤(m:ℝ)*(Q:ℝ) := by exact_mod_cast hb
        rw [←mul_div_assoc]
        exact (div_le_iff₀ hQr).2 hh
      have hP : P₁<m*Q := by
        have hh : (P₁:ℝ)<(m:ℝ)*(Q:ℝ) := by
          have hx : (2:ℝ)*(P₁:ℝ)≤(m:ℝ)*(Q:ℝ) := by exact_mod_cast hb
          linarith only [hx,show (0:ℝ)<P₁ by exact_mod_cast hP₁]
        exact_mod_cast hh
      rw [if_pos hX] at h
      have hP₁p : 0<(P₁:ℝ)/((m:ℝ)*(Q:ℝ)) := by positivity
      have hP₁p' : (P₁:ℝ)/((m:ℝ)*(Q:ℝ))<1 :=
        (div_lt_one (by positivity)).2 (by exact_mod_cast hP)
      have hNon' := binScore_nonneg_signed hm₀ (le_refl m) hP₁p hP₁p'
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hP₁p'.le hmR.le)
      have hs' := (finite_score_ticks_sound (le_refl m) ((hm.trans hM).trans hN) hP₁ hP
        ((Nat.mul_le_mul_right _ (hm.trans hM)).trans hS) hNon').1
      rw [hGone hm₀ hP₁ hP] at hs'
      exact mul_le_mul ha.1 (hs'.trans h.1) (by positivity) ha₀
    · rename_i hb
      have hX : ¬2*((P₁:ℝ)/(Q:ℝ))≤m := by
        intro hh
        apply hb
        have hW : ((2:ℝ)*(P₁:ℝ))/(Q:ℝ)≤m := by rwa [mul_div_assoc]
        exact_mod_cast (div_le_iff₀ hQr).1 hW
      rw [if_neg hX] at h
      have hlog := (logDirected48_sound (P:=2) (Q:=1) (fuel:=1) (by decide) (by decide) (by decide)).1
      norm_num only [Nat.cast_ofNat,div_one] at hlog
      have hlogm := mul_le_mul_of_nonneg_left hlog hmR.le
      have hlow : (roundScoreLo18 ((m*(logDirected48 2 1 1).1:ℕ):Int):ℝ)/2^18≤(m:ℝ)*log 2 := by
        apply roundScoreLo18_sound (by positivity)
        push_cast
        convert hlogm using 1 <;> ring
      exact mul_le_mul ha.1 (hlow.trans h.1) (by positivity) ha₀
  · rw [finite_tick_lift]
    exact mul_le_mul ha.2 (h.2.trans hs) hz (ha₀.trans ha.2)

#print axioms inwardFiniteAtom18_sound
end SharpKL
