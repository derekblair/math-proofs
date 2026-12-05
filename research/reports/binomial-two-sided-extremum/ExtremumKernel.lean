import Mathlib
namespace BinomialTwoSided
open Real Set

theorem symmetric_center_strict {f : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Icc (2/5:ℝ) (3/5:ℝ)) f)
    (hsymm : ∀ p, f (1-p) = f p)
    {p : ℝ} (hp : p ∈ Icc (2/5:ℝ) (3/5:ℝ)) (hne : p ≠ 1/2) :
    f p < f (1/2) := by
  have hp' : 1-p ∈ Icc (2/5:ℝ) (3/5:ℝ) :=
    ⟨by linarith [hp.2],by linarith [hp.1]⟩
  have hne' : p ≠ 1-p := fun h => hne (by linarith)
  have h := hconc.2 hp hp' hne'
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul, hsymm] at h
  have he : (1/2:ℝ)*p+(1/2:ℝ)*(1-p)=1/2 := by ring
  rw [he] at h
  linarith

theorem improved_two_cutoff {a C : ℝ} (ha : 0<a) (h : a ≤ 1/28) (hC : C ≤ 10858/10000) :
    2+√π+C/√a ≤ 2/√a-1 := by
  have hpos : 0 < √a := sqrt_pos.2 ha
  have hpi : √π ≤ (1773/1000 : ℝ) :=
    (sqrt_le_left (by norm_num)).2 (by linarith [pi_lt_d4])
  have hm : (3+√π)*√a ≤ (4773/1000 : ℝ)*√a :=
    mul_le_mul_of_nonneg_right (by linarith) hpos.le
  have hb : (4773/1000 : ℝ)*√a ≤ 9142/10000 := by
    have hh : √a ≤ (9142/10000 : ℝ)/(4773/1000) :=
      (sqrt_le_left (by norm_num)).2 (h.trans (by norm_num))
    have hh' := (le_div_iff₀ (by norm_num : (0:ℝ)<4773/1000)).1 hh
    simpa [mul_comm] using hh'
  have hmain : 3+√π+C/√a ≤ 2/√a := by
    apply (le_div_iff₀ hpos).2
    calc
      (3+√π+C/√a)*√a = (3+√π)*√a+C := by ring_nf; field_simp [hpos.ne']
      _ ≤ 2 := by linarith
  linarith
#print axioms symmetric_center_strict
#print axioms improved_two_cutoff
end BinomialTwoSided
