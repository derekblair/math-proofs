namespace AgrawalIV1
open Real
open scoped BigOperators

noncomputable def poissonIntervalFit (l u k : ℕ) : ℝ :=
  max ((l:ℝ)/1024) (min (k:ℝ) ((u:ℝ)/1024))

noncomputable def poissonIntervalBox (l u : ℕ) (a : ℝ) : ℝ :=
    ∑ k ∈ Finset.range 1600, poissonMode k*exp (-a*poissonDev (k:ℝ) (poissonIntervalFit l u k))

def poissonIntervalWidth (l u i : ℕ) : ℕ :=
  let m := l/1024
  let d := max i m-min i m
  1+(d-2*(u.sqrt/32+1))/5

def poissonIntervalDev (l u i v : ℕ) : ℕ :=
  if 1024*(v-1)<l then poissonQuickIntDev (v-1) l else
  if u<1024*i then poissonQuickIntDev i u else 0

def poissonIntervalTerm (l u r i v : ℕ) : ℕ :=
  (v-i)*poissonQuickMass i*
    expFast40 (quickExpIndex (devExpIndex (rateScaled r) (poissonIntervalDev l u i v)))

def poissonIntervalRow (l u r : ℕ) : ℕ :=
  clippedBlockFold 1600 (poissonIntervalWidth l u) (poissonIntervalTerm l u r) 1600 0 +65536

theorem poissonIntervalDev_sound {l u i v k : ℕ}
    (hlu : l ≤ u) (hu : 0 < u) (hi : i ≤ k) (hk : k < v) :
    (poissonIntervalDev l u i v:ℝ) ≤ (2:ℝ)^40*poissonDev (k:ℝ) (poissonIntervalFit l u k) := by
  have hluR : (l:ℝ)/1024 ≤ (u:ℝ)/1024 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlu) (by norm_num)
  have huR : 0 < (u:ℝ)/1024 := div_pos (by exact_mod_cast hu) (by norm_num)
  unfold poissonIntervalDev
  split_ifs with hL hU
  · have hL' : (1024:ℝ)*((v-1:ℕ):ℝ) < l := by exact_mod_cast hL
    have hV : ((v-1:ℕ):ℝ) ≤ (l:ℝ)/1024 := (le_div_iff₀ (by norm_num)).2 (by linarith)
    have hK : (k:ℝ) ≤ ((v-1:ℕ):ℝ) := by exact_mod_cast (show k≤v-1 by omega)
    have hl : 0 < l := by omega
    have hlR : 0 < (l:ℝ)/1024 := div_pos (by exact_mod_cast hl) (by norm_num)
    unfold poissonIntervalFit
    rw [min_eq_left ((hK.trans hV).trans hluR),max_eq_left (hK.trans hV)]
    exact (poissonQuickIntDev_sound _ _ hl).trans
      (mul_le_mul_of_nonneg_left (poissonDev_count_left (by positivity) hK hV hlR) (by positivity))
  · have hU' : (u:ℝ) < 1024*(i:ℝ) := by exact_mod_cast hU
    have hI : (u:ℝ)/1024 ≤ (i:ℝ) := (div_le_iff₀ (by norm_num)).2 (by linarith)
    have hK : (i:ℝ) ≤ (k:ℝ) := by exact_mod_cast hi
    unfold poissonIntervalFit
    rw [min_eq_right (hI.trans hK),max_eq_right hluR]
    exact (poissonQuickIntDev_sound _ _ hu).trans
      (mul_le_mul_of_nonneg_left (poissonDev_count_right huR hI hK) (by positivity))
  · by_cases he : k=0
    · subst k
      have hf : 0 ≤ poissonIntervalFit l u 0 :=
        (show 0 ≤ (l:ℝ)/1024 by positivity).trans (le_max_left _ _)
      simpa [poissonDev] using mul_nonneg (show 0 ≤ (2:ℝ)^40 by positivity) hf
    · have hK : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
      have hp : 0 < poissonIntervalFit l u k :=
        (lt_min hK huR).trans_le (le_max_right _ _)
      simpa using mul_nonneg (show 0 ≤ (2:ℝ)^40 by positivity)
        (poissonDev_nonneg hK.le hp)

theorem poissonIntervalTerm_sound (l u r i v : ℕ) (hlu : l ≤ u) (hu : 0 < u) :
    ∑ k ∈ Finset.Ico i v, poissonMode k*exp (-rateLo r*poissonDev (k:ℝ) (poissonIntervalFit l u k))
      ≤ (poissonIntervalTerm l u r i v:ℝ)/(2:ℝ)^80 := by
  let b := (poissonQuickMass i:ℝ)/(2:ℝ)^40
  let c := (expFast40 (quickExpIndex (devExpIndex (rateScaled r) (poissonIntervalDev l u i v))):ℝ)/(2:ℝ)^40
  calc
    _ ≤ ∑ k ∈ Finset.Ico i v, b*c := by
      apply Finset.sum_le_sum
      intro k hk
      have hi := (Finset.mem_Ico.1 hk).1
      have hK := (Finset.mem_Ico.1 hk).2
      have hd := poissonIntervalDev_sound hlu hu hi hK
      have hm := (poissonMode_antitone hi).trans (poissonQuickMass_sound i)
      rw [rateLo_eq_scaled]
      exact mul_le_mul hm (quickExpUpper_sound _ _ hd) (exp_nonneg _) (by positivity)
    _ = _ := by
      rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
      unfold poissonIntervalTerm b c
      push_cast
      ring

theorem poissonIntervalBox_le_row (l u r : ℕ) (hlu : l ≤ u) (hu : 0 < u) :
    poissonIntervalBox l u (rateLo r) ≤ (poissonIntervalRow l u r:ℝ)/(2:ℝ)^80 := by
  have H := clippedBlockFold_sound (width:=poissonIntervalWidth l u) (M:=1600) (D:=(2:ℝ)^80)
    (by positivity) (fun i v _ _ => poissonIntervalTerm_sound l u r i v hlu hu) 1600 0 (by decide)
  unfold poissonIntervalBox
  rw [Nat.Ico_zero_eq_range] at H
  exact H.trans (div_le_div_of_nonneg_right
    (by unfold poissonIntervalRow; exact_mod_cast Nat.le_add_right _ _) (by positivity))

theorem poissonHead_le_interval {l u : ℕ} {q a : ℝ} (ha : 0 ≤ a) (hq : 0 < q)
    (hL : (l:ℝ)/1024 ≤ q) (hU : q ≤ (u:ℝ)/1024) :
    poissonTiltedHead q a ≤ poissonIntervalBox l u a := by
  unfold poissonTiltedHead poissonIntervalBox
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (poissonMode_nonneg _)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (poissonDev_clamp_min (by positivity) hq hL hU) (neg_nonpos.2 ha))

#print axioms poissonIntervalBox_le_row
end AgrawalIV1
