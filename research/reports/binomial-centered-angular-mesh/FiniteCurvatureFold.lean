
namespace AgrawalIV1
open Real Set
open scoped BigOperators

noncomputable def finiteFitHead (L N : ℕ) (a q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (min N 1599+1), tiltFitTerm (N:ℝ) k (selfModeCap L k) a q

noncomputable def finiteFitFirst (L N : ℕ) (a q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (min N 1599+1), (k:ℝ)*tiltFitTerm (N:ℝ) k (selfModeCap L k) a q

def curveHeadNum (N l u x y r : ℕ) (m : ℕ → ℕ) : ℕ :=
  let M := min N 1599+1
  clippedBlockFold M (finiteIntervalWidth l u) (fun i v => finiteIntervalTermFn N x y r i v m) M 0

def curveFirstNum (N l u r : ℕ) (m : ℕ → ℕ) : ℕ :=
  let M := min N 1599+1
  clippedBlockFold M (finiteIntervalWidth l u)
    (fun i v => (v-1)*finiteIntervalTermFn N l u r i v m) M 0

theorem finiteFitHead_le_num (L N l u x y r : ℕ) (m : ℕ → ℕ) {q : ℝ}
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ (m k:ℝ)/(2:ℝ)^40)
    (hq : 0<q) (hx : (x:ℝ)/1024≤q) (hy : q≤(y:ℝ)/1024)
    (hyN : y<1024*N) :
    finiteFitHead L N (rateLo r) q ≤ (curveHeadNum N l u x y r m:ℝ)/(2:ℝ)^80 := by
  let M := min N 1599+1
  have hxy : x≤y := by
    have h := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<1024)).1 (hx.trans hy)
    exact_mod_cast h
  have hy₀ : 0<y := by
    exact_mod_cast (show 0<(y:ℝ) from (div_pos_iff_of_pos_right (by norm_num)).1 (hq.trans_le hy))
  have hyN' : (y:ℝ)/1024<(N:ℝ) := (div_lt_iff₀ (by norm_num)).2
    (by exact_mod_cast (show y<N*1024 by omega))
  have ha : 0≤rateLo r := by rw [rateLo_eq_scaled]; positivity
  have hg (k : ℕ) (hk : k≤N) :
      tiltFitTerm (N:ℝ) k (selfModeCap L k) (rateLo r) q ≤
      selfModeCap L k*exp (-rateLo r*countKL (N:ℝ) k (poissonIntervalFit x y k)) := by
    unfold tiltFitTerm poissonIntervalFit
    apply mul_le_mul_of_nonneg_left _ (selfModeCap_nonneg L k)
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (countKL_clamp_min (by positivity) (by exact_mod_cast hk) hyN' hq hx hy) (neg_nonpos.2 ha))
  have hb : ∀ i v, i<v → v≤M →
      (∑ k ∈ Finset.Ico i v, tiltFitTerm (N:ℝ) k (selfModeCap L k) (rateLo r) q) ≤
        (finiteIntervalTermFn N x y r i v m:ℝ)/(2:ℝ)^80 := by
    intro i v hi hv
    refine (Finset.sum_le_sum (fun k hk => hg k (by have := (Finset.mem_Ico.mp hk).2; dsimp [M] at hv; omega))).trans ?_
    exact finiteIntervalTerm_soundFn L N x y r i v m hA hxy hy₀ hyN hi hv
  have h := clippedBlockFold_sound (width:=finiteIntervalWidth l u) (M:=M) (D:=(2:ℝ)^80)
    (by positivity) hb M 0 (Nat.sub_le _ _)
  unfold finiteFitHead curveHeadNum
  simpa only [Nat.Ico_zero_eq_range] using h

theorem finiteFitFirst_le_num (L N l u r : ℕ) (m : ℕ → ℕ) {q : ℝ}
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ (m k:ℝ)/(2:ℝ)^40)
    (hq : 0<q) (hx : (l:ℝ)/1024≤q) (hy : q≤(u:ℝ)/1024)
    (hyN : u<1024*N) :
    finiteFitFirst L N (rateLo r) q ≤ (curveFirstNum N l u r m:ℝ)/(2:ℝ)^80 := by
  let M := min N 1599+1
  have hxy : l≤u := by
    have h := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<1024)).1 (hx.trans hy)
    exact_mod_cast h
  have hy₀ : 0<u := by
    exact_mod_cast (show 0<(u:ℝ) from (div_pos_iff_of_pos_right (by norm_num)).1 (hq.trans_le hy))
  have hyN' : (u:ℝ)/1024<(N:ℝ) := (div_lt_iff₀ (by norm_num)).2
    (by exact_mod_cast (show u<N*1024 by omega))
  have ha : 0≤rateLo r := by rw [rateLo_eq_scaled]; positivity
  have hb : ∀ i v, i<v → v≤M →
      (∑ k ∈ Finset.Ico i v, (k:ℝ)*tiltFitTerm (N:ℝ) k (selfModeCap L k) (rateLo r) q) ≤
        (((v-1)*finiteIntervalTermFn N l u r i v m:ℕ):ℝ)/(2:ℝ)^80 := by
    intro i v hi hv
    let F (k : ℕ) := selfModeCap L k*exp (-rateLo r*countKL (N:ℝ) k (poissonIntervalFit l u k))
    have hF (k : ℕ) : 0≤F k := mul_nonneg (selfModeCap_nonneg _ _) (exp_nonneg _)
    have hC (k : ℕ) (hk : k∈Finset.Ico i v) : tiltFitTerm (N:ℝ) k (selfModeCap L k) (rateLo r) q≤F k := by
      have hkN : k≤N := by have := (Finset.mem_Ico.mp hk).2; dsimp [M] at hv; omega
      dsimp [tiltFitTerm,F,poissonIntervalFit]
      apply mul_le_mul_of_nonneg_left _ (selfModeCap_nonneg L k)
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (countKL_clamp_min (by positivity) (by exact_mod_cast hkN) hyN' hq hx hy) (neg_nonpos.2 ha))
    calc
      _ ≤ ∑ k ∈ Finset.Ico i v, ((v-1:ℕ):ℝ)*F k := by
        apply Finset.sum_le_sum
        intro k hk
        have hkv : (k:ℝ) ≤ ((v-1:ℕ):ℝ) := by
          exact_mod_cast (show k≤v-1 by have := (Finset.mem_Ico.mp hk).2; omega)
        exact (mul_le_mul_of_nonneg_left (hC k hk) (by positivity)).trans
          (mul_le_mul_of_nonneg_right hkv (hF k))
      _ ≤ _ := by
        rw [← Finset.mul_sum, Nat.cast_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (finiteIntervalTerm_soundFn L N l u r i v m hA hxy hy₀ hyN hi hv) (by positivity)
  have h := clippedBlockFold_sound (width:=finiteIntervalWidth l u) (M:=M) (D:=(2:ℝ)^80)
    (by positivity) hb M 0 (Nat.sub_le _ _)
  unfold finiteFitFirst curveFirstNum
  simpa only [Nat.Ico_zero_eq_range] using h

#print axioms finiteFitHead_le_num
#print axioms finiteFitFirst_le_num
end AgrawalIV1
