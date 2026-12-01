import SharpKLOutwardGrid

namespace SharpKL
open Real Set SharpKL.Cover

private theorem scale18_pos : (0:ℝ)<capScale18 := by norm_num [capScale18]

theorem kernelExpPeak18 : exp (-1:ℝ)≤(kernelPeak18:ℝ)/(capScale18:ℝ) := by
  simpa [kernel] using kernelPeak18_sound (1:ℝ)

theorem tailKernel_nonneg (z : ℝ) : 0≤tailKernel z := by
  unfold tailKernel
  split
  · rename_i hz
    unfold kernel
    exact mul_nonneg (by linarith only [hz]) (exp_pos _).le
  · positivity

def tailTick18 (L : ℕ) : ℕ :=
    if bandScale35≤L then kernelFastGrid18 (floorCap32 L) else kernelPeak18

theorem tailTick18_sound {L : ℕ} {z : ℝ}
    (hL : (L:ℝ)/(bandScale35:ℝ)≤z) : tailKernel z≤(tailTick18 L:ℝ)/(capScale18:ℝ) := by
  unfold tailTick18
  by_cases h1 : bandScale35≤L
  · rw [ite_eq_left h1]
    have hZ : 1≤z := by
      apply le_trans _ hL
      apply (le_div_iff₀ (by norm_num [bandScale35])).2
      simpa only [one_mul] using (show (bandScale35:ℝ)≤L by exact_mod_cast h1)
    unfold tailKernel
    rw [ite_eq_left hZ]
    have hU : (32768:ℝ)≤(bandScale35:ℝ)+1 := by norm_num [bandScale35]
    let U : ℕ := max (bandScale35+1) ⌈z*(bandScale35:ℝ)⌉₊
    have hUC : z≤(U:ℝ)/(bandScale35:ℝ) := by
      apply (le_div_iff₀ (by norm_num [bandScale35])).2
      apply (Nat.le_ceil _).trans
      exact_mod_cast (le_max_right (bandScale35+1) ⌈z*(bandScale35:ℝ)⌉₊)
    have h := bandCap18_sound hL hUC
    simpa only [bandCap18,ite_eq_left h1] using h
  · rw [ite_eq_right h1]
    unfold tailKernel
    split
    · exact kernelPeak18_sound _
    · exact kernelExpPeak18

def tailNode18 (P Q A K D : ℕ) : ℕ := tailTick18 (A*shapeLower18 P Q K D)

theorem tailNode18_sound {P Q A K D : ℕ} {z : ℝ}
    (hp : P<Q) (hK : K≤D) (hD : 0<D) (hSize : Q*D≤2^129) (hQSize : Q≤2^129)
    (hz : ((A:ℝ)/(tiltScale17:ℝ))*outwardShapeClosed ((P:ℝ)/(Q:ℝ)) ((K:ℝ)/(D:ℝ))≤z) :
    tailKernel z≤(tailNode18 P Q A K D:ℝ)/(capScale18:ℝ) := by
  unfold tailNode18
  apply tailTick18_sound
  have h := mul_le_mul_of_nonneg_left (outwardShapeTicks18_sound hp hK hD hSize hQSize).1
    (show 0≤(A:ℝ)/(tiltScale17:ℝ) by positivity)
  apply (le_trans _ h).trans hz
  push_cast
  norm_num [bandScale35,tiltScale17]
  ring_nf
  exact le_rfl

def varNumer (W C : ℕ) : ℕ := (2*W-capScale18)*C

theorem varNumer_sound {W C : ℕ} {h f : ℝ}
    (hh : 1≤h) (hW : h≤(W:ℝ)/(capScale18:ℝ))
    (hf : 0≤f) (hC : f≤(C:ℝ)/(capScale18:ℝ)) :
    (2*h-1)*f ≤ (varNumer W C:ℝ)/(capScale18:ℝ)^2 := by
  have hS : (0:ℝ)<capScale18 := scale18_pos
  have hWW : (capScale18:ℝ)≤2*(W:ℝ) := by
    have hh' := (le_div_iff₀ hS).1 (hh.trans hW)
    linarith only [hh',Nat.cast_nonneg (α:=ℝ) W]
  have hNat : capScale18≤2*W := by exact_mod_cast hWW
  have he : (2*((W:ℝ)/(capScale18:ℝ))-1)*((C:ℝ)/(capScale18:ℝ)) =
      (varNumer W C:ℝ)/(capScale18:ℝ)^2 := by
    unfold varNumer
    rw [Nat.cast_mul,Nat.cast_sub hNat,Nat.cast_mul,Nat.cast_ofNat]
    field_simp [hS.ne']
  have h2 : 2*h-1≤2*((W:ℝ)/(capScale18:ℝ))-1 := by linarith only [hW]
  have h0 : 0≤2*((W:ℝ)/(capScale18:ℝ))-1 := by linarith only [hh,hW]
  exact (mul_le_mul h2 hC hf h0).trans_eq he

theorem jacWeight_ge_one {p y : ℝ} (hp : 0≤p) (hp' : p<1)
    (hy : y ∈ Icc (0:ℝ) 1) : 1≤jacWeight p y := by
  have hm := jacWeight_mono hp hp' (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,by norm_num⟩) hy hy.1
  rwa [jacWeight_zero] at hm

def mainRoot18 (A : ℕ) : ℕ := rootRat18 (100*A) (157*tiltScale17)
def atomRoot18 (A : ℕ) : ℕ := 2*rootRat18 A (512*tiltScale17)
def deltaRoot18 : ℕ := 2*rootRat18 1 512

theorem mainRoot18_sound {τ : ℝ} {A : ℕ} (hτ : 0≤τ) (h : τ≤(A:ℝ)/(tiltScale17:ℝ)) :
    sqrt (2*τ/π) ≤ (mainRoot18 A:ℝ)/(capScale18:ℝ) := by
  unfold mainRoot18
  apply rootRat18_sound (by decide) (by positivity)
  have hh : (157:ℝ)/50≤π := by linarith only [pi_gt_d2]
  calc
    _ ≤ 2*τ/(157/50) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hh
    _ ≤ 2*((A:ℝ)/(tiltScale17:ℝ))/(157/50) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (by norm_num)
    _ = _ := by push_cast; norm_num [tiltScale17]; ring

theorem atomRoot18_sound {a B : ℝ} {A : ℕ} (ha : 0≤a) (hB : 512≤B)
    (h : a*B≤(A:ℝ)/(tiltScale17:ℝ)) :
    2*sqrt a≤(atomRoot18 A:ℝ)/(capScale18:ℝ) := by
  have hR : a≤(A:ℝ)/((512*tiltScale17:ℕ):ℝ) := by
    push_cast
    have ha' := (mul_le_mul_of_nonneg_left hB ha).trans h
    apply (le_div_iff₀ (by norm_num [tiltScale17])).2
    norm_num [tiltScale17] at ha' ⊢
    linarith only [ha']
  have hS := mul_le_mul_of_nonneg_left (rootRat18_sound (by decide) ha hR) (by norm_num : (0:ℝ)≤2)
  unfold atomRoot18
  push_cast
  convert hS using 1 <;> ring

theorem deltaRoot18_sound {B : ℝ} (hB : 512≤B) :
    2*sqrt (1/B)≤(deltaRoot18:ℝ)/(capScale18:ℝ) := by
  have hP : 0<B := by linarith only [hB]
  have hR : 1/B≤(1:ℝ)/512 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hB
  have hS := mul_le_mul_of_nonneg_left
    (rootRat18_sound (U:=1) (V:=512) (z:=1/B) (by decide) (by positivity) (by exact_mod_cast hR))
    (by norm_num : (0:ℝ)≤2)
  unfold deltaRoot18
  push_cast
  convert hS using 1 <;> ring

#print axioms tailNode18_sound
#print axioms varNumer_sound
#print axioms mainRoot18_sound
#print axioms atomRoot18_sound
#print axioms deltaRoot18_sound
end SharpKL
