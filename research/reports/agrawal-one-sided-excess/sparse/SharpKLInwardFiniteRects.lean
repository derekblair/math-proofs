import SharpKLInwardFiniteOrderMono

namespace SharpKL
open Real Set

theorem inward_finite_score_rect {m M n k : ℕ} (hm : m≤n) (hM : n≤M)
    (hk : 0<k) (hkn : k<n) {p q₀ q₁ : ℝ} (hp : 0<p) (hp' : p<1)
    (hQ₀ : 0<q₀) (hQ : (n:ℝ)*p∈Icc q₀ q₁) (hg : (n:ℝ)*p≤k) :
    let l := max m (k+1)
    (if q₁≤(k:ℝ) then binScore M k (q₁/(M:ℝ)) else 0)≤binScore n k p ∧
    binScore n k p≤binScore l k (q₀/(l:ℝ)) := by
  let l := max m (k+1)
  have hn₀ : 0<n := by omega
  have hn : (0:ℝ)<n := by exact_mod_cast hn₀
  have hL : l≤n := max_le hm (by omega)
  have hlK : k<l := (Nat.lt_succ_self k).trans_le (le_max_right _ _)
  have hl : (0:ℝ)<l := by exact_mod_cast (hk.trans hlK)
  have hkR : (k:ℝ)<n := by exact_mod_cast hkn
  have hKR : (k:ℝ)<l := by exact_mod_cast hlK
  have hq₀ : q₀≤k := hQ.1.trans hg
  have hhi := binScore_antitone hkn.le (div_pos hQ₀ hn) ((div_le_iff₀ hn).2 (by
    simpa only [mul_comm p] using hQ.1)) hp' hg
  have hhi' := signed_binScore_antitone_order hk hlK.le hL hQ₀ hq₀ (hq₀.trans_lt hKR)
  refine ⟨?_,hhi.trans hhi'⟩
  split
  · rename_i h
    have hq₁ : 0<q₁ := hQ₀.trans_le (hQ.1.trans hQ.2)
    have hr : q₁/(n:ℝ)<1 := (div_lt_one hn).2 (h.trans_lt hkR)
    have h1 : (n:ℝ)*(q₁/(n:ℝ))=q₁ := by field_simp [hn.ne']
    have hq₁p : p≤q₁/(n:ℝ) := (le_div_iff₀ hn).2 (by
      simpa only [mul_comm p] using hQ.2)
    have h0 := binScore_antitone hkn.le hp hq₁p hr (by rw [h1]; exact h)
    exact (signed_binScore_antitone_order hk hkn.le hM hq₁ h (h.trans_lt hkR)).trans h0
  · exact binScore_nonneg_signed hn₀ hkn.le hp hp' hg

theorem inward_finite_atom_rect {m M n : ℕ} (hm₀ : 0<m) (hm : m≤n) (hM : n≤M) {p q₀ q₁ : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (hQ₀ : 0<q₀) (hQ : (n:ℝ)*p∈Icc q₀ q₁) :
    let w := if 2*q₁≤(m:ℝ) then (m:ℝ)*log ((m:ℝ)/q₁) else (m:ℝ)*log 2
    w≤binScore n n p ∧ binScore n n p≤(M:ℝ)*log ((M:ℝ)/q₀) := by
  have hNr : (0:ℝ)<n := by exact_mod_cast (hm₀.trans_le hm)
  have hmR : (0:ℝ)<m := by exact_mod_cast hm₀
  have hmr : (m:ℝ)≤n := by exact_mod_cast hm
  have hMr : (n:ℝ)≤M := by exact_mod_cast hM
  have hp₁ : p<1 := by linarith only [hp']
  have hQ1 : 0<q₁ := hQ₀.trans_le (hQ.1.trans hQ.2)
  have hP : (n:ℝ)/((n:ℝ)*p)=p⁻¹ := by field_simp [hNr.ne',hp.ne']
  have hE := binScore_intensity_form (hm₀.trans_le hm) (hm₀.trans_le hm) (le_refl n) hp hp₁
  simp only [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero] at hE
  have hP2 : (2:ℝ)≤(n:ℝ)/((n:ℝ)*p) := by
    rw [hP]
    rw [←one_div]
    apply (le_div_iff₀ hp).2
    linarith only [hp']
  have hL := Real.log_le_log (by norm_num : (0:ℝ)<2) hP2
  have hNon : 0≤log ((n:ℝ)/((n:ℝ)*p)) := (Real.log_nonneg (by norm_num : (1:ℝ)≤2)).trans hL
  rw [hE]
  refine ⟨?_,?_⟩
  · split
    · rename_i hh
      have hX : (m:ℝ)/q₁≤(n:ℝ)/((n:ℝ)*p) :=
        div_le_div₀ hNr.le hmr (by positivity) hQ.2
      exact mul_le_mul hmr (Real.log_le_log (by positivity) hX) (by
        apply Real.log_nonneg
        apply (le_div_iff₀ hQ1).2
        linarith only [hh,hQ1]) hNr.le
    · exact mul_le_mul hmr hL (Real.log_nonneg (by norm_num)) hNr.le
  · have hX : (n:ℝ)/((n:ℝ)*p)≤(M:ℝ)/q₀ :=
      div_le_div₀ (hNr.le.trans hMr) hMr hQ₀ hQ.1
    exact mul_le_mul hMr (Real.log_le_log (by positivity) hX) hNon (hNr.le.trans hMr)

#print axioms inward_finite_score_rect
#print axioms inward_finite_atom_rect
end SharpKL
