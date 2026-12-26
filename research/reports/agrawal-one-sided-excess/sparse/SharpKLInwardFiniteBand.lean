import SharpKLInwardFiniteRects
import SharpKLOutwardMidWeight

namespace SharpKL
open Real Set SharpKL.Cover

theorem finite_score_ticks_sound {n k P Q : ℕ}
    (hk : k≤n) (hn : n≤2^129) (hP : 0<P) (hPQ : P<n*Q) (hQ : n*Q≤2^129)
    (hNon : 0≤binScore n k ((P:ℝ)/((n:ℝ)*(Q:ℝ)))) :
    ((roundScoreLo18 ((scoreBounds48 n k P (n*Q)).1):ℝ)/2^18 ≤
      binScore n k ((P:ℝ)/((n:ℝ)*(Q:ℝ)))) ∧
    binScore n k ((P:ℝ)/((n:ℝ)*(Q:ℝ))) ≤
      (roundScoreHi18 ((scoreBounds48 n k P (n*Q)).2):ℝ)/2^18 := by
  have h := scoreBounds48_sound hk hn hP hPQ hQ
  push_cast at h
  exact ⟨roundScoreLo18_sound hNon h.1,roundScoreHi18_sound hNon h.2⟩

theorem finite_tick_lift (A L : ℕ) :
    ((A*L:ℕ):ℝ)/(bandScale35:ℝ)=
      ((A:ℝ)/(tiltScale17:ℝ))*((L:ℝ)/2^18) := by
  push_cast
  norm_num [bandScale35,tiltScale17]
  ring

def inwardFiniteLo (M k P Q : ℕ) : ℕ :=
  if P≤k*Q then roundScoreLo18 (scoreBounds48 M k P (M*Q)).1 else 0

def inwardFiniteHi (m k P Q : ℕ) : ℕ :=
  let l := max m (k+1)
  roundScoreHi18 (scoreBounds48 l k P (l*Q)).2

def inwardFiniteBand18 (m M k P₀ P₁ Q A₀ A₁ : ℕ) : ℕ :=
  bandCap18 (A₀*inwardFiniteLo M k P₁ Q) (A₁*inwardFiniteHi m k P₀ Q)

theorem inwardFiniteBand18_sound {m M n k P₀ P₁ Q A₀ A₁ : ℕ} {p a : ℝ}
    (hm : m≤n) (hM : n≤M) (hMn : M≤2^129) (hS : M*Q≤2^129)
    (hk : 0<k) (hkn : k<n) (hP₀ : 0<P₀) (hP₁ : 0<P₁) (hQ : 0<Q)
    (hp : 0<p) (hp' : p<1)
    (hq : (n:ℝ)*p∈Icc ((P₀:ℝ)/(Q:ℝ)) ((P₁:ℝ)/(Q:ℝ)))
    (ha : a∈Icc ((A₀:ℝ)/(tiltScale17:ℝ)) ((A₁:ℝ)/(tiltScale17:ℝ))) :
    gatedKernel n k p a≤(inwardFiniteBand18 m M k P₀ P₁ Q A₀ A₁:ℝ)/(capScale18:ℝ) := by
  let l := max m (k+1)
  have hn : 0<n := hk.trans hkn
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have hL : l≤n := max_le hm (by omega)
  have hl : 0<l := by dsimp [l]; omega
  have hln : l≤M := hL.trans hM
  have hKL : k<l := by dsimp [l]; omega
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  have hMr : (0:ℝ)<M := by exact_mod_cast (hn.trans_le hM)
  have hLR : (0:ℝ)<l := by exact_mod_cast hl
  have hA : 0≤a := (by positivity : 0≤(A₀:ℝ)/(tiltScale17:ℝ)).trans ha.1
  unfold gatedKernel
  split
  · rename_i hg
    have hZ := binScore_nonneg_signed hn hkn.le hp hp' hg.le
    have hb := inward_finite_score_rect hm hM hk hkn hp hp' (by positivity) hq hg.le
    dsimp only at hb
    unfold inwardFiniteBand18
    apply bandCap18_sound
    · rw [finite_tick_lift]
      unfold inwardFiniteLo
      split
      · rename_i hpk
        have hkQ : (P₁:ℝ)/(Q:ℝ)≤(k:ℝ) := (div_le_iff₀ hQr).2 (by exact_mod_cast hpk)
        have hPM : P₁<M*Q := hpk.trans_lt (Nat.mul_lt_mul_of_pos_right (hkn.trans_le hM) hQ)
        rw [if_pos hkQ] at hb
        have he : (P₁:ℝ)/((M:ℝ)*(Q:ℝ))=((P₁:ℝ)/(Q:ℝ))/(M:ℝ) := by ring
        have hsg : (M:ℝ)*((P₁:ℝ)/((M:ℝ)*(Q:ℝ)))≤k := by
          rw [he]
          simpa only [mul_div_cancel₀ _ hMr.ne'] using hkQ
        have hNon := binScore_nonneg_signed (hn.trans_le hM) (hkn.le.trans hM)
          (show 0<(P₁:ℝ)/((M:ℝ)*(Q:ℝ)) by positivity)
          ((div_lt_one (by positivity)).2 (by exact_mod_cast hPM)) hsg
        have hLw := (finite_score_ticks_sound (hkn.le.trans hM) hMn hP₁ hPM hS hNon).1
        rw [he] at hLw
        exact mul_le_mul ha.1 (hLw.trans hb.1) (by positivity) hA
      · simp only [Nat.cast_zero,zero_div,mul_zero]
        positivity
    · rw [finite_tick_lift]
      have hkQ : (P₀:ℝ)/(Q:ℝ)≤(k:ℝ) := hq.1.trans hg.le
      have hPK : P₀≤k*Q := by exact_mod_cast ((div_le_iff₀ hQr).1 hkQ)
      have hPl : P₀<l*Q := hPK.trans_lt (Nat.mul_lt_mul_of_pos_right hKL hQ)
      have he : (P₀:ℝ)/((l:ℝ)*(Q:ℝ))=((P₀:ℝ)/(Q:ℝ))/(l:ℝ) := by ring
      have hsg : (l:ℝ)*((P₀:ℝ)/((l:ℝ)*(Q:ℝ)))≤k := by
        rw [he]
        simpa only [mul_div_cancel₀ _ hLR.ne'] using hkQ
      have hNon := binScore_nonneg_signed hl hKL.le
        (show 0<(P₀:ℝ)/((l:ℝ)*(Q:ℝ)) by positivity)
        ((div_lt_one (by positivity)).2 (by exact_mod_cast hPl)) hsg
      have hUp := (finite_score_ticks_sound hKL.le (hln.trans hMn) hP₀ hPl
        ((Nat.mul_le_mul_right _ hln).trans hS) hNon).2
      rw [he] at hUp
      unfold inwardFiniteHi
      exact mul_le_mul ha.2 (hb.2.trans hUp) hZ (hA.trans ha.2)
  · positivity

#print axioms inwardFiniteBand18_sound
end SharpKL
