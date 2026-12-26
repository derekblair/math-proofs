import SharpKLInwardTinyPIntegrals
import SharpKLOutwardHighIntensity

namespace SharpKL
open Real Set

theorem inward_high_intensity_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (ha' : a≤1) (hMass : 512≤(n:ℝ)*p) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  by_cases hH : 288≤a*(n:ℝ)
  · exact inward_high_sample_tilt hn hp hp' ha ha' hMass hH
  · by_cases hL : a*(n:ℝ)≤9/25
    · exact inward_small_sample_tilt hp hp' hMass ha hL
    · by_cases hP : (2:ℝ)^(-96:ℤ)≤p
      · exact inward_compact_sharp hn ha ⟨hP,hp'⟩
          ⟨by linarith only [le_of_not_ge hL],le_of_not_ge hH⟩ hMass
      · exact tiny_inward_middle_sharp hn hp (le_of_not_ge hP) hMass ha
          ⟨le_of_not_ge hL,le_of_not_ge hH⟩

/-- Both signs of the binomial KL moment satisfy the sharp normalized
derivative cap at every tilt once the smaller expected count is at least 512. -/
theorem both_signs_high_intensity_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a) (ha' : a≤1)
    (hMass : 512≤(n:ℝ)*min p (1-p)) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 ∧
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a)≤2/exp 1 := by
  by_cases h : p≤1/2
  · have hpp : p≤1-p := by linarith only [h]
    rw [min_eq_left hpp] at hMass
    exact ⟨inward_high_intensity_sharp hn hp h ha ha' hMass,
      outward_high_intensity_sharp hn hp h ha ha' hMass⟩
  · have hhalf : 1-p≤1/2 := by have hh := le_of_not_ge h; linarith only [hh]
    have hpp : 1-p≤p := by linarith only [hhalf]
    rw [min_eq_right hpp] at hMass
    have hq : 0<1-p := sub_pos.mpr hp'
    have hO := outward_high_intensity_sharp hn hq hhalf ha ha' hMass
    rw [show 1-(1-p)=p by ring] at hO
    exact ⟨hO,inward_high_intensity_sharp hn hq hhalf ha ha' hMass⟩

#print axioms both_signs_high_intensity_sharp
end SharpKL
