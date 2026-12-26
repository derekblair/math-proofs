import SharpKLInwardMovingJacobian

namespace SharpKL
open Real Set

noncomputable def movingSplit (p : ℝ) : ℝ := sqrt ((1-2*p)/(1-p))

theorem movingSplit_mem {p : ℝ} (hp : 0<p) (hp' : p≤1/2) :
    movingSplit p ∈ Icc (0:ℝ) 1 := by
  have h0 : 0<1-p := by linarith only [hp']
  refine ⟨sqrt_nonneg _,?_⟩
  unfold movingSplit
  exact (sqrt_le_sqrt ((div_le_iff₀ h0).2 (by linarith only [hp] : 1-2*p≤1*(1-p)))).trans_eq sqrt_one

theorem movingSplit_sq {p : ℝ} (hp' : p≤1/2) :
    movingSplit p ^ 2 = (1-2*p)/(1-p) := by
  unfold movingSplit
  exact sq_sqrt (div_nonneg (by linarith only [hp']) (by linarith only [hp']))

theorem movingLowLeft_sq {p u : ℝ} (hp : 0<p) (hp' : p≤1) :
    movingLowLeft p u ^ 2 = 2*meanStep p (u^2/2) := by
  unfold movingLowLeft meanStep
  rw [sq_sqrt (add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg _)))]
  ring

theorem movingLowRight_sq {p u : ℝ} (hp' : p≤1) (hu : u∈Icc (0:ℝ) 1) :
    movingLowRight p u ^ 2 = 2*(1-meanStep p (u^2/2)) := by
  have hs : u^2≤1 := by simpa using pow_le_pow_left₀ hu.1 hu.2 2
  unfold movingLowRight meanStep
  rw [sq_sqrt (mul_nonneg (sub_nonneg.mpr hp') (by linarith only [hs]))]
  ring

theorem movingHighRight_sq {p u : ℝ} (hp' : p≤1) :
    movingHighRight p u ^ 2 = 2*(1-meanStep p (1-u^2/2)) := by
  unfold movingHighRight meanStep
  rw [mul_pow, sq_sqrt (sub_nonneg.mpr hp')]
  ring

theorem movingLowLeft_zero (p : ℝ) : movingLowLeft p 0 = sqrt (2*p) := by
  simp [movingLowLeft]

theorem movingHighRight_zero (p : ℝ) : movingHighRight p 0 = 0 := by
  simp [movingHighRight]

theorem movingRight_one (p : ℝ) :
    movingLowRight p 1 = sqrt (1-p) ∧ movingHighRight p 1 = sqrt (1-p) := by
  norm_num [movingLowRight,movingHighRight]

theorem movingLeft_split {p : ℝ} (_hp : 0<p) (hp' : p≤1/2) :
    movingLowLeft p (movingSplit p)=1 := by
  have h : 1-p≠0 := by linarith only [hp']
  unfold movingLowLeft
  rw [movingSplit_sq hp']
  rw [show 2*p+(1-p)*((1-2*p)/(1-p))=1 by field_simp [h]; ring]
  exact sqrt_one

theorem movingRight_split {p : ℝ} (hp' : p≤1/2) :
    movingLowRight p (movingSplit p)=1 := by
  have h : 1-p≠0 := by linarith only [hp']
  unfold movingLowRight
  rw [movingSplit_sq hp']
  rw [show (1-p)*(2-(1-2*p)/(1-p))=1 by field_simp [h]; ring]
  exact sqrt_one

theorem movingLowLeft_mem {p u : ℝ} (_hp : 0<p) (hp' : p≤1/2)
    (hu : u∈Icc (0:ℝ) (movingSplit p)) :
    movingLowLeft p u ∈ Icc (0:ℝ) 1 := by
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 2)
    (show 0≤1-p by linarith only [hp'])
  have he : 2*p+(1-p)*(movingSplit p)^2=1 := by
    rw [movingSplit_sq hp']
    field_simp [show 1-p≠0 by linarith only [hp']]
    <;> ring
  refine ⟨sqrt_nonneg _,?_⟩
  unfold movingLowLeft
  exact (sqrt_le_sqrt (show _≤(1:ℝ) by linarith only [hh,he])).trans_eq sqrt_one

theorem movingLowRight_mem {p u : ℝ} (hp' : p≤1/2)
    (hu : u∈Icc (movingSplit p) 1) :
    movingLowRight p u ∈ Icc (0:ℝ) 1 := by
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0≤movingSplit p from sqrt_nonneg _) hu.1 2)
    (show 0≤1-p by linarith only [hp'])
  have he : (1-p)*(2-(movingSplit p)^2)=1 := by
    rw [movingSplit_sq hp']
    field_simp [show 1-p≠0 by linarith only [hp']]
    <;> ring
  refine ⟨sqrt_nonneg _,?_⟩
  unfold movingLowRight
  exact (sqrt_le_sqrt (show _≤(1:ℝ) by linarith only [hh,he])).trans_eq sqrt_one

theorem movingHighRight_mem {p u : ℝ} (hp : 0≤p)
    (hu : u∈Icc (0:ℝ) 1) : movingHighRight p u ∈ Icc (0:ℝ) 1 := by
  have hs : sqrt (1-p)≤1 := (sqrt_le_sqrt (show 1-p≤(1:ℝ) by linarith only [hp])).trans_eq sqrt_one
  unfold movingHighRight
  exact ⟨mul_nonneg (sqrt_nonneg _) hu.1,(mul_le_mul_of_nonneg_right hs hu.1).trans (by simpa using hu.2)⟩

#print axioms movingSplit_mem
#print axioms movingLowLeft_mem
#print axioms movingLowRight_mem
#print axioms movingHighRight_mem
#print axioms movingLeft_split
#print axioms movingRight_split
end SharpKL
