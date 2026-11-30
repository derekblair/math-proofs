
namespace AgrawalIV1
open Real BigOperators BinomialAngularKL

def coarseIntensityCap (i : ℕ) : ℕ :=
  min (blockHi i * 512) (min (800*1024)
    (400*1024 + ceilDivNat (640000*1024) (blockLo i)))

private theorem coarse_intensity_le_cap {i n : ℕ} {p : ℝ}
    (hL : blockLo i ≤ n) (hH : n ≤ blockHi i) (hp : 0 < p) (hp₂ : p ≤ 1/2)
    (hvar : (n:ℝ)*p*(1-p) ≤ 400) :
    (n:ℝ)*p ≤ (coarseIntensityCap i:ℝ)/1024 := by
  have hL₀ : 0 < (blockLo i:ℝ) := by exact_mod_cast blockLo_pos i
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le hL₀ (by exact_mod_cast hL)
  have hH' : (n:ℝ)≤blockHi i := by exact_mod_cast hH
  have hL' : (blockLo i:ℝ)≤n := by exact_mod_cast hL
  have hhalf : (n:ℝ)*p ≤ (n:ℝ)/2 := by
    have := mul_le_mul_of_nonneg_left hp₂ hn.le
    linarith
  have hv : (n:ℝ)*p*(1-(n:ℝ)*p/(n:ℝ)) ≤ 400 := by
    rw [show (n:ℝ)*p/(n:ℝ)=p by field_simp [hn.ne']]
    exact hvar
  obtain ⟨h800,hex⟩ := sparse_intensity_caps hn (mul_nonneg hn.le hp.le) hhalf hv
  have hceil := le_ceilDivNat_mul (640000*1024) (blockLo i) (blockLo_pos i)
  have hceil' : (640000*1024:ℝ) ≤
      (ceilDivNat (640000*1024) (blockLo i):ℝ)*(blockLo i:ℝ) := by exact_mod_cast hceil
  have hd := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤640000) hL₀ hL'
  have hd' : 640000/(blockLo i:ℝ) ≤
      (ceilDivNat (640000*1024) (blockLo i):ℝ)/1024 := by
    apply (div_le_div_iff₀ hL₀ (by norm_num)).2
    exact hceil'
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<1024)).2
  unfold coarseIntensityCap
  push_cast
  apply le_min (by nlinarith)
  apply le_min (by linarith)
  linarith

noncomputable def coarseIntensityLo (j : ℕ) : ℝ := ((j-1:ℕ):ℝ)^2/1024
noncomputable def coarseIntensityHi (cap j : ℕ) : ℝ := (min (j*j) cap:ℝ)/1024

/-- The squared grid covers the positive intensity domain. Picking a
ceiling makes the top endpoint of the clipped last box valid too. -/
theorem coarse_intensity_grid_cover {cap : ℕ} {v : ℝ} (hv : 0 < v)
    (hcap : v ≤ (cap:ℝ)/1024) (h800 : cap ≤ 800*1024) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 906 ∧ (j-1)^2 < cap ∧
      coarseIntensityLo j ≤ v ∧ v ≤ coarseIntensityHi cap j := by
  let x := 32 * sqrt v
  let j := ⌈x⌉₊
  have hx : 0 < x := mul_pos (by norm_num) (sqrt_pos.2 hv)
  have hceil : x ≤ (j:ℝ) := Nat.le_ceil x
  have hj : 0 < j := by
    by_contra! hj0
    have hz : j=0 := by omega
    simp [hz] at hceil
    linarith
  have hpv : (((j-1):ℕ):ℝ) < x := by
    rw [Nat.cast_sub (by omega : 1≤j),Nat.cast_one]
    have hh := Nat.ceil_lt_add_one hx.le
    change (j:ℝ) < x+1 at hh
    linarith
  have hx2 : x^2 = 1024*v := by
    unfold x
    nlinarith [sq_sqrt hv.le]
  have hpos : 0 < x+(((j-1):ℕ):ℝ) := by positivity
  have hl : (((j-1):ℕ):ℝ)^2 < x^2 := by
    nlinarith [mul_pos (sub_pos.mpr hpv) hpos]
  have hu := pow_le_pow_left₀ hx.le hceil 2
  rw [hx2] at hl hu
  have hc : (cap:ℝ) ≤ 800*1024 := by exact_mod_cast h800
  have hjMax : j ≤ 906 := by
    apply Nat.ceil_le.2
    have hy : x^2 < (906:ℝ)^2 := by rw [hx2]; linarith
    norm_num
    nlinarith
  refine ⟨j,hj,hjMax,?_,?_,?_⟩
  · have h : (((j-1):ℕ):ℝ)^2 < (cap:ℝ) := by linarith
    exact_mod_cast h
  · unfold coarseIntensityLo; linarith
  · unfold coarseIntensityHi
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<1024)).2
    exact le_min (by nlinarith) (by linarith)

def coarseDevAtScaled (N k z : ℕ) : ℕ :=
  devLowerAt censusLogLo N k (logRatScaled z 1024).2
    (logRatScaled (N*1024-z) 1024).2

theorem coarseDevAtScaled_sound (N k z : ℕ) (hk : k ≤ N) (hz : 0 < z) (hzN : z < N*1024) :
    (coarseDevAtScaled N k z:ℝ) ≤ (2:ℝ)^40*countKL (N:ℝ) k ((z:ℝ)/1024) := by
  have hq : 0 < (z:ℝ)/1024 := div_pos (by exact_mod_cast hz) (by norm_num)
  have hzR : (z:ℝ) < (N:ℝ)*1024 := by exact_mod_cast hzN
  have hqN : (z:ℝ)/1024 < (N:ℝ) := (div_lt_iff₀ (by norm_num)).2 hzR
  have hU := (logRatScaled_sound hz (show 0 < (1024:ℕ) by decide)).2
  have hV := (logRatScaled_sound (show 0 < N*1024-z by omega)
    (show 0 < (1024:ℕ) by decide)).2
  have he : ((N*1024-z:ℕ):ℝ)/(1024:ℝ)=(N:ℝ)-(z:ℝ)/1024 := by
    rw [Nat.cast_sub hzN.le,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simp only [Nat.cast_ofNat] at hU hV
  rw [he] at hV
  exact devLowerAt_sound censusLogLo hk hq hqN _ _
    (fun j hj ↦ (censusLog_bounds j hj).1) hU hV

def coarseLoNumerator (j : ℕ) : ℕ := (j-1)^2
def coarseHiNumerator (i j : ℕ) : ℕ := min (j*j) (coarseIntensityCap i)

def coarseCellDev (i j k : ℕ) : ℕ :=
  let l := coarseLoNumerator j
  let u := coarseHiNumerator i j
  if 1024*k < l then coarseDevAtScaled (blockHi i) k l else
  if u < 1024*k then coarseDevAtScaled (blockHi i) k u else 0

theorem coarseCellDev_sound (i j k : ℕ) (hj : 0 < j) (hjcap : (j-1)^2 < coarseIntensityCap i)
    (hk : k ≤ blockHi i) :
    (coarseCellDev i j k:ℝ) ≤ (2:ℝ)^40*countKL (blockHi i:ℝ) k
      (max (coarseIntensityLo j) (min (k:ℝ) (coarseIntensityHi (coarseIntensityCap i) j))) := by
  let l := coarseLoNumerator j
  let u := coarseHiNumerator i j
  have heL : coarseIntensityLo j = (l:ℝ)/1024 := by
    unfold coarseIntensityLo l coarseLoNumerator
    push_cast
    rfl
  have heU : coarseIntensityHi (coarseIntensityCap i) j = (u:ℝ)/1024 := by
    unfold coarseIntensityHi u coarseHiNumerator
    push_cast
    rfl
  have hlu : l ≤ u := by
    unfold l u coarseLoNumerator coarseHiNumerator
    apply le_min ?_ hjcap.le
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hU : u < blockHi i*1024 := by
    have hc : coarseIntensityCap i ≤ blockHi i*512 := by unfold coarseIntensityCap; exact min_le_left _ _
    have ht : 0 < blockHi i := by omega
    have hm : u ≤ coarseIntensityCap i := min_le_right _ _
    omega
  have hu : 0 < u := by
    unfold u coarseHiNumerator
    exact lt_min (Nat.mul_pos hj hj) (by omega)
  have hluR : (l:ℝ) ≤ u := by exact_mod_cast hlu
  have hluD : (l:ℝ)/1024 ≤ (u:ℝ)/1024 :=
    div_le_div_of_nonneg_right hluR (by norm_num)
  rw [heL,heU]
  unfold coarseCellDev
  change ((if 1024*k < l then coarseDevAtScaled (blockHi i) k l else
    if u < 1024*k then coarseDevAtScaled (blockHi i) k u else 0 : ℕ):ℝ) ≤ _
  split_ifs with hL hR
  · have hLr : (1024:ℝ)*k < l := by exact_mod_cast hL
    have hL' : (k:ℝ) ≤ (l:ℝ)/1024 := (le_div_iff₀ (by norm_num)).2 (by linarith)
    rw [min_eq_left (hL'.trans hluD),max_eq_left hL']
    exact coarseDevAtScaled_sound _ _ _ hk (by omega) (hlu.trans_lt hU)
  · have hRr : (u:ℝ) < (1024:ℝ)*k := by exact_mod_cast hR
    have hR' : (u:ℝ)/1024 ≤ (k:ℝ) := (div_le_iff₀ (by norm_num)).2 (by linarith)
    rw [min_eq_right hR',max_eq_right hluD]
    exact coarseDevAtScaled_sound _ _ _ hk hu hU
  · have hLl : l ≤ 1024*k := le_of_not_gt hL
    have hRr : 1024*k ≤ u := le_of_not_gt hR
    have hLl' : (l:ℝ) ≤ (1024:ℝ)*k := by exact_mod_cast hLl
    have hRr' : (1024:ℝ)*k ≤ (u:ℝ) := by exact_mod_cast hRr
    have ha : (l:ℝ)/1024 ≤ k := (div_le_iff₀ (by norm_num)).2 (by linarith)
    have hb : (k:ℝ) ≤ (u:ℝ)/1024 := (le_div_iff₀ (by norm_num)).2 (by linarith)
    rw [min_eq_left hb,max_eq_right ha]
    simp [countKL,poissonDev_self]

def coarseSecantRow (i j r : ℕ) : ℕ :=
  rowFastNumerator (blockHi i) r (fastCellMass i) (coarseCellDev i j)

noncomputable def coarseRateMoment (i j : ℕ) (a : ℝ) : ℝ :=
  rateMoment (selfModeCap (blockLo i))
    (fun k : ℕ ↦ countKL (blockHi i:ℝ) k
      (max (coarseIntensityLo j) (min (k:ℝ) (coarseIntensityHi (coarseIntensityCap i) j))))
    (Finset.range (min (blockHi i) 1599 +1)) ((1/2:ℝ)^64) a

noncomputable def coarseEnvelope (i j r : ℕ) : ℝ := coarseRateMoment i j (rateLo r)

theorem coarseEnvelope_le_rowFast (i j r : ℕ) (mass dev : ℕ → ℕ)
    (hmass : ∀ k ∈ Finset.range (min (blockHi i) 1599 +1),
      selfModeCap (blockLo i) k ≤ (mass k:ℝ)/(2:ℝ)^40)
    (hdev : ∀ k ∈ Finset.range (min (blockHi i) 1599 +1),
      (dev k:ℝ) ≤ (2:ℝ)^40*countKL (blockHi i:ℝ) k
        (max (coarseIntensityLo j) (min (k:ℝ) (coarseIntensityHi (coarseIntensityCap i) j)))):
    coarseEnvelope i j r ≤ (rowFastNumerator (blockHi i) r mass dev:ℝ)/(2:ℝ)^80 := by
  let s := Finset.range (min (blockHi i) 1599 + 1)
  let g := fun k : ℕ ↦
    mass k * expFast40 (devExpIndex (rateScaled r) (dev k))
  have hh :
    ∑ k ∈ s, selfModeCap (blockLo i) k *
      exp (-rateLo r * countKL (blockHi i:ℝ) k
        (max (coarseIntensityLo j) (min (k:ℝ) (coarseIntensityHi (coarseIntensityCap i) j)))) ≤
    ∑ k ∈ s, ((g k:ℕ):ℝ)/(2:ℝ)^80 := by
    apply Finset.sum_le_sum
    intro k hk
    rw [rateLo_eq_scaled]
    calc
      _ ≤ (mass k:ℝ)/(2:ℝ)^40 *
          (expFast40 (devExpIndex (rateScaled r) (dev k)):ℝ)/(2:ℝ)^40 := by
        rw [mul_div_assoc]
        exact mul_le_mul (hmass k hk) (devExpIndex_fast_sound _ _ (hdev k hk))
          (exp_pos _).le (by positivity)
      _ = _ := by unfold g; push_cast; ring
  rw [← Finset.sum_div] at hh
  unfold coarseEnvelope coarseRateMoment rateMoment rowFastNumerator
  push_cast
  rw [add_div,show (65536:ℝ)/(2:ℝ)^80=(1/2:ℝ)^64 by norm_num]
  dsimp only [g,s] at hh
  push_cast at hh
  exact add_le_add_left hh ((1/2:ℝ)^64)


private theorem coarseRate_le_tangent_of_row (i j r : ℕ) (q : ℚ)
    (hj : 0 < j) (hjcap : (j-1)^2 < coarseIntensityCap i)
    (hnum : (coarseSecantRow i j r:ℤ) ≤ tangentNumerator q (rateScaled r)) :
    coarseRateMoment i j (rateLo r) ≤ tangentLine (q:ℝ) (rateLo r) := by
  change coarseEnvelope i j r ≤ _
  have h := coarseEnvelope_le_rowFast i j r (fastCellMass i) (coarseCellDev i j)
    (fun k _ ↦ modeMassFast_sound censusLogLo censusLogHi (blockLo i) k
      (fun l hl ↦ (censusLog_bounds l hl).1) (fun l hl ↦ (censusLog_bounds l hl).2)) (by
        intro k hk
        have hn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact coarseCellDev_sound i j k hj hjcap (hn.trans (min_le_left _ _)))
  have hh : (coarseSecantRow i j r:ℝ) ≤ (tangentNumerator q (rateScaled r):ℝ) := by
    exact_mod_cast hnum
  exact h.trans ((div_le_div_of_nonneg_right hh (by positivity)).trans
    (tangentNumerator_sound q r))

/-- One row at the shared rate is compared to both rational tangents. -/
def CoarseSecantGuard (q₀ q₁ : ℚ) : Prop := ∀ i < 210, ∀ j : ℕ, 0 < j → j ≤ 906 →
    (j-1)^2 < coarseIntensityCap i →
    (coarseSecantRow i j 10:ℤ) ≤ tangentNumerator q₀ (rateScaled 10) ∧
    (coarseSecantRow i j 32:ℤ) ≤ min (tangentNumerator q₀ (rateScaled 32))
      (tangentNumerator q₁ (rateScaled 32)) ∧
    (coarseSecantRow i j 56:ℤ) ≤ tangentNumerator q₁ (rateScaled 56)

private theorem coarseRate_secant (i j : ℕ) (q : ℚ) (u v a : ℝ)
    (hq : 0 < q) (huv : u < v) (hua : u ≤ a) (hav : a ≤ v) (ha : 0 < a)
    (h₀ : coarseRateMoment i j u ≤ tangentLine (q:ℝ) u)
    (h₁ : coarseRateMoment i j v ≤ tangentLine (q:ℝ) v) :
    coarseRateMoment i j a ≤ rateBound a := by
  unfold coarseRateMoment at *
  exact secant_tangent_guard _ _ _ _ _ _ _ _ (fun _ _ ↦ selfModeCap_nonneg _ _)
    (by exact_mod_cast hq) huv hua hav ha h₀ h₁

/-- Continuous sparse-middle bound from only three checked rates per
intensity box. The row proposition remains a separate computation. -/
theorem middle_sparse_of_coarse_secants {n : ℕ} {p a : ℝ} {q₀ q₁ : ℚ}
    (hn : 0 < n) (hn' : n ≤ 54999)
    (hp : 0 < p) (hp₂ : p ≤ 1/2) (hvar : (n:ℝ)*p*(1-p) ≤ 400)
    (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8)
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hguard : CoarseSecantGuard q₀ q₁) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  obtain ⟨i,hi,hL,hH⟩ := block_cover n hn hn'
  have hLambda := coarse_intensity_le_cap hL hH hp hp₂ hvar
  have hcap : coarseIntensityCap i ≤ 800*1024 := by
    unfold coarseIntensityCap
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hcapR : (coarseIntensityCap i:ℝ) ≤ 800*1024 := by exact_mod_cast hcap
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨j,hj,hj₁,hjcap,hlo,hhi⟩ := coarse_intensity_grid_cover (mul_pos hnr hp) hLambda hcap
  have hN : 0 < (blockHi i:ℝ) := lt_of_lt_of_le hnr (by exact_mod_cast hH)
  have hm : min (j*j) (coarseIntensityCap i) ≤ blockHi i*512 :=
    (min_le_right _ _).trans (by unfold coarseIntensityCap; exact min_le_left _ _)
  have hmR : (min (j*j) (coarseIntensityCap i):ℝ) ≤ (blockHi i:ℝ)*512 := by exact_mod_cast hm
  have hupper : coarseIntensityHi (coarseIntensityCap i) j < (blockHi i:ℝ) := by
    unfold coarseIntensityHi
    linarith
  have ha₀ : 0 < a := by linarith
  have hm := binomial_middle_le_block (a:=a) (a₀:=a) hn hL hH hp (by linarith)
    (by linarith) hlo hhi hupper ha₀.le le_rfl ha (by linarith)
  change _ ≤ coarseRateMoment i j a at hm
  obtain ⟨h0,h1,h2⟩ := hguard i hi j hj hj₁ hjcap
  have hh0 := coarseRate_le_tangent_of_row i j 10 q₀ hj hjcap h0
  have hh1 := coarseRate_le_tangent_of_row i j 32 q₀ hj hjcap
    (h1.trans (min_le_left _ _))
  have hh1' := coarseRate_le_tangent_of_row i j 32 q₁ hj hjcap
    (h1.trans (min_le_right _ _))
  have hh2 := coarseRate_le_tangent_of_row i j 56 q₁ hj hjcap h2
  by_cases hh : a ≤ rateLo 32
  · exact hm.trans (coarseRate_secant i j q₀ _ _ _ hq₀ (by norm_num [rateLo])
      (by norm_num [rateLo]; linarith) hh ha₀ hh0 hh1)
  · exact hm.trans (coarseRate_secant i j q₁ _ _ _ hq₁ (by norm_num [rateLo])
      (le_of_not_ge hh) (by norm_num [rateLo]; linarith) ha₀ hh1' hh2)

#print axioms coarse_intensity_grid_cover
#print axioms coarseCellDev_sound
#print axioms middle_sparse_of_coarse_secants
end AgrawalIV1
