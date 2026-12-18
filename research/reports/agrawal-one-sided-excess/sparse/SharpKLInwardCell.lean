import SharpKLInwardKernelRect

namespace SharpKL
open Real Set MeasureTheory SharpKL.Cover
open scoped BigOperators

def inwardCellLo (hi : Bool) (N j : ℕ) : ℕ :=
  if hi then 2*N^2-(j+1)^2 else j^2

def inwardCellHi (hi : Bool) (N j : ℕ) : ℕ :=
  if hi then 2*N^2-j^2 else (j+1)^2

def inwardCellWeight18 (hi : Bool) (P Q N j : ℕ) : ℕ :=
  if hi then inwardUpperWeightRat18 P Q (j+1) N else inwardLowerWeightRat18 P Q (j+1) N

def inwardCellInt (hi : Bool) (P₀ P₁ Q A₀ A₁ B N j : ℕ) : ℕ :=
  inwardKernelRect18 P₀ P₁ Q A₀ A₁ B
    (inwardCellLo hi N j) (inwardCellHi hi N j) (2*N^2) *
  inwardCellWeight18 hi P₀ Q N j

noncomputable def inwardCellC (hi : Bool) (u : ℝ) : ℝ :=
  if hi then 1-u^2/2 else u^2/2

noncomputable def inwardCellW (hi : Bool) (p u : ℝ) : ℝ :=
  if hi then inwardUpperWeight p u else inwardLowerWeight p u

private theorem inwardCellArg {N j : ℕ} (hi : Bool) (hN : 0<N) (hj : j<N)
    {u : ℝ} (hu : u∈Icc ((j:ℝ)/(N:ℝ)) ((((j+1:ℕ):ℝ))/(N:ℝ))) :
    inwardCellC hi u∈Icc ((inwardCellLo hi N j:ℝ)/((2*N^2:ℕ):ℝ))
      ((inwardCellHi hi N j:ℝ)/((2*N^2:ℕ):ℝ)) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have ht : 0≤u := (by positivity : (0:ℝ)≤(j:ℝ)/(N:ℝ)).trans hu.1
  have hL := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(j:ℝ)/(N:ℝ)) hu.1 2
  have hR := pow_le_pow_left₀ ht hu.2 2
  have hkR := (Nat.pow_le_pow_left (show j+1≤N by omega) 2).trans
    (show N^2≤2*N^2 by omega)
  have hkL := (Nat.pow_le_pow_left (show j≤N by omega) 2).trans
    (show N^2≤2*N^2 by omega)
  have hh (a : ℕ) : ((a^2:ℕ):ℝ)/((2*N^2:ℕ):ℝ)=((a:ℝ)/(N:ℝ))^2/2 := by
    push_cast
    field_simp [hn.ne']
    <;> ring
  have hh' (a : ℕ) (ha : a^2≤2*N^2) :
      ((2*N^2-a^2:ℕ):ℝ)/((2*N^2:ℕ):ℝ)=1-((a:ℝ)/(N:ℝ))^2/2 := by
    rw [←hh]
    rw [Nat.cast_sub ha]
    have hDen : ((2*N^2:ℕ):ℝ)≠0 := by positivity
    field_simp [hDen]
  cases hi
  · simp only [inwardCellC,inwardCellLo,inwardCellHi,Bool.false_eq_true,ite_false]
    rw [hh,hh]
    exact ⟨by linarith only [hL],by linarith only [hR]⟩
  · simp only [inwardCellC,inwardCellLo,inwardCellHi,ite_true]
    rw [hh' _ hkR,hh' _ hkL]
    exact ⟨by linarith only [hR],by linarith only [hL]⟩

theorem inwardCellInt_sound {P₀ P₁ Q A₀ A₁ B N j : ℕ} {p σ u : ℝ}
    (hi : Bool) (hp₀ : 0<P₀) (hp₁ : P₁<Q) (hB : 0<B) (hN : 0<N) (hj : j<N)
    (hSize : Q*(2*N^2)≤2^129)
    (hp : p∈Icc ((P₀:ℝ)/(Q:ℝ)) ((P₁:ℝ)/(Q:ℝ)))
    (hσ : σ∈Icc ((A₀:ℝ)/(B:ℝ)) ((A₁:ℝ)/(B:ℝ)))
    (hu : u∈Icc ((j:ℝ)/(N:ℝ)) ((((j+1:ℕ):ℝ))/(N:ℝ))) :
    kernel (σ*unitUpperKL p (meanStep p (inwardCellC hi u)))*inwardCellW hi p u ≤
      (inwardCellInt hi P₀ P₁ Q A₀ A₁ B N j:ℝ)/(capScale18:ℝ)^2 := by
  have hQ : (0:ℝ)<Q := by exact_mod_cast Nat.zero_lt_of_lt hp₁
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hp01 : (P₀:ℝ)<Q := by
    apply lt_of_le_of_lt ((div_le_div_iff_of_pos_right hQ).1 (hp.1.trans hp.2))
    exact_mod_cast hp₁
  have hp0Q : P₀<Q := by exact_mod_cast hp01
  have hp1 : p≤1 := hp.2.trans ((div_le_one hQ).2 (by exact_mod_cast hp₁.le))
  have hj' : j+1≤N := Nat.succ_le_of_lt hj
  have hr : (((j+1:ℕ):ℝ)/(N:ℝ))∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hn).2 (by exact_mod_cast hj')⟩
  have hu' : u∈Icc (0:ℝ) 1 := ⟨(by positivity : (0:ℝ)≤(j:ℝ)/(N:ℝ)).trans hu.1,hu.2.trans hr.2⟩
  have hD : 0<2*N^2 := by positivity
  have hTop : inwardCellHi hi N j≤2*N^2 := by
    cases hi
    · exact (Nat.pow_le_pow_left hj' 2).trans (by omega)
    · exact Nat.sub_le _ _
  have hK := inwardGatedKernelRect18_sound hp₀ hp₁ hB hD hTop hSize hp (inwardCellArg hi hN hj hu) hσ
  have hW : inwardCellW hi p u≤(inwardCellWeight18 hi P₀ Q N j:ℝ)/(capScale18:ℝ) := by
    cases hi
    · exact (inward_lower_weight_box (by positivity) hp1 hp.1 hu' hr hu.2).trans
        (inwardLowerWeightRat18_sound hp₀ hp0Q hj' hN)
    · exact (inward_upper_weight_box (by positivity) hp1 hp.1 hu' hr hu.2).trans
        (inwardUpperWeightRat18_sound hp0Q hj' hN)
  have hw0 : 0 ≤ inwardCellW hi p u := by
    cases hi <;> simp [inwardCellW,inwardUpperWeight,inwardLowerWeight,sqrt_nonneg]
  have hm := mul_le_mul hK hW hw0 (by positivity)
  refine hm.trans_eq ?_
  unfold inwardCellInt
  push_cast
  ring

#print axioms inwardCellInt_sound

def inwardIntegralInt (hi : Bool) (P₀ P₁ Q A₀ A₁ B N : ℕ) : ℕ :=
  ∑ j ∈ Finset.range N, inwardCellInt hi P₀ P₁ Q A₀ A₁ B N j

theorem inwardIntegralInt_sound {P₀ P₁ Q A₀ A₁ B N : ℕ} {p σ : ℝ}
    (hi : Bool) (hp₀ : 0<P₀) (hp₁ : P₁<Q) (hB : 0<B) (hN : 0<N)
    (hSize : Q*(2*N^2)≤2^129)
    (hp : p∈Icc ((P₀:ℝ)/(Q:ℝ)) ((P₁:ℝ)/(Q:ℝ)))
    (hσ : σ∈Icc ((A₀:ℝ)/(B:ℝ)) ((A₁:ℝ)/(B:ℝ))) :
    (∫ u in (0:ℝ)..1, kernel (σ*unitUpperKL p (meanStep p (inwardCellC hi u)))*inwardCellW hi p u)
      ≤ (inwardIntegralInt hi P₀ P₁ Q A₀ A₁ B N:ℝ)/((N:ℝ)*(capScale18:ℝ)^2) := by
  have hQ : (0:ℝ)<Q := by exact_mod_cast Nat.zero_lt_of_lt hp₁
  have hp0 : 0<p := (by positivity : 0<(P₀:ℝ)/Q).trans_le hp.1
  have hp1 : p≤1 := hp.2.trans ((div_le_one hQ).2 (by exact_mod_cast hp₁.le))
  have hS (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : u^2≤1 := by
    simpa using pow_le_pow_left₀ hu.1 hu.2 2
  have hW : ContinuousOn (inwardCellW hi p) (Icc (0:ℝ) 1) := by
    cases hi
    · unfold inwardCellW
      simp only [Bool.false_eq_true,ite_false]
      unfold inwardLowerWeight inwardLowerWeightSq
      apply Real.continuous_sqrt.comp_continuousOn
      apply ContinuousOn.div
      · apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro u _
        have hn := mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg u)
        linarith only [hn,hp0]
      · fun_prop
      · intro u hu
        linarith only [hS u hu]
    · unfold inwardCellW
      simp only [ite_true]
      unfold inwardUpperWeight inwardUpperWeightSq
      apply Real.continuous_sqrt.comp_continuousOn
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro u hu
      have hn := mul_le_mul_of_nonneg_left (hS u hu) (sub_nonneg.mpr hp1)
      linarith only [hn,hp0]
  have hZ : Continuous (fun u => σ*unitUpperKL p (meanStep p (inwardCellC hi u))) := by
    have hh : Continuous (fun u => meanStep p (inwardCellC hi u)) := by
      cases hi <;> simp only [inwardCellC,meanStep,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
    exact continuous_const.mul ((unitUpperKL_continuous p).comp hh)
  have hG : Continuous kernel := by unfold kernel; fun_prop
  have h := unit_integral_upper_mesh hN ((hG.comp hZ).continuousOn.mul hW)
    (fun j => (inwardCellInt hi P₀ P₁ Q A₀ A₁ B N j:ℝ)/(capScale18:ℝ)^2)
    (fun j hj u hu => inwardCellInt_sound hi hp₀ hp₁ hB hN (by omega : j<N) hSize hp hσ hu)
  apply h.trans_eq
  unfold inwardIntegralInt
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms inwardIntegralInt_sound
end SharpKL
