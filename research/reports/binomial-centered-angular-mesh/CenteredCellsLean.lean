namespace AgrawalIV1
open Real Set MeasureTheory intervalIntegral

noncomputable def centerHalf (n : ℕ) : ℝ := 1/(2*(n:ℝ))
noncomputable def centeredRadius (n : ℕ) : ℝ :=
  centerAngle (1/(n:ℝ))-centerAngle (centerHalf n)
noncomputable def centeredCell (n k : ℕ) : Set ℝ :=
  Ioc (centerAngle ((k:ℝ)/n-centerHalf n)) (centerAngle ((k:ℝ)/n+centerHalf n))

theorem centerAngle_mono : Monotone centerAngle := fun _ _ h =>
  arcsin_le_arcsin (sqrt_le_sqrt h)

theorem centerAngle_reflection {q : ℝ} (h₀ : 0 ≤ q) :
    centerAngle (1-q) = π/2-centerAngle q := by
  have ha : 0 ≤ centerAngle q := arcsin_nonneg.2 (sqrt_nonneg q)
  have hb : centerAngle q ≤ π/2 := arcsin_le_pi_div_two _
  have hc : cos (centerAngle q) = √(1-q) := by
    rw [centerAngle,cos_arcsin,sq_sqrt h₀]
  have hs : sin (π/2-centerAngle q) = √(1-q) := by
    rw [sin_pi_div_two_sub,hc]
  change arcsin (√(1-q)) = _
  rw [←hs]
  exact arcsin_sin (by linarith [pi_pos]) (by linarith)

theorem centeredRadius_nonneg (n : ℕ) : 0 ≤ centeredRadius n := by
  apply sub_nonneg.2
  apply centerAngle_mono
  rw [centerHalf,show (1:ℝ)/(2*(n:ℝ))=(1/(n:ℝ))/2 by ring]
  linarith [show 0 ≤ (1:ℝ)/(n:ℝ) by positivity]

theorem center_half_translation {n : ℕ} (hn : 2 ≤ n) {q : ℝ}
    (h0 : centerHalf n ≤ q) (h1 : q ≤ 1-2*centerHalf n) :
    centerAngle (q+centerHalf n)-centerAngle q ≤ centeredRadius n := by
  let d := centerHalf n
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hd : 0 < d := by dsimp [d,centerHalf]; positivity
  have hd' : 2*d = 1/(n:ℝ) := by dsimp [d,centerHalf]; ring
  have hd2 : 2*d ≤ 1 := (hd' ▸ (div_le_one hn0).2 (by linarith))
  have hh := centerAngle_half_gap_le (l:=d) (r:=1-2*d) (x:=q) hd.le hd
    (show 1-2*d+d<1 by linarith) h0 h1
  have hR : centerAngle (1-2*d+d)-centerAngle (1-2*d) = centeredRadius n := by
    rw [show 1-2*d+d=1-d by ring,centerAngle_reflection hd.le,centerAngle_reflection (by positivity : 0≤2*d)]
    change π/2-centerAngle d-(π/2-centerAngle (2*d))=centerAngle (1/(n:ℝ))-centerAngle d
    rw [hd']
    ring
  have hL : centerAngle (d+d)-centerAngle d = centeredRadius n := by
    change centerAngle (d+d)-centerAngle d = centerAngle (1/(n:ℝ))-centerAngle d
    rw [←hd']
    ring_nf
  rwa [hL,hR,max_self] at hh

private theorem centeredHalf_bounds {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    2*centerHalf n ≤ (k:ℝ)/n ∧ (k:ℝ)/n ≤ 1-2*centerHalf n := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have h1 : (1:ℝ)≤k := by exact_mod_cast hk
  have h2 : (k:ℝ)+1≤n := by exact_mod_cast hkn
  have he : 2*centerHalf n=1/(n:ℝ) := by unfold centerHalf; ring
  rw [he]
  exact ⟨div_le_div_of_nonneg_right h1 hn0.le, by
    rw [le_sub_iff_add_le,←add_div]
    exact (div_le_one hn0).2 h2⟩

theorem centeredCell_weight_density {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    centerHalf n*centerDensity ((k:ℝ)/n) ≤ volume.real (centeredCell n k) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hd : 0 < centerHalf n := by unfold centerHalf; positivity
  obtain ⟨h0,h1⟩ := centeredHalf_bounds hk hkn
  have hle : centerAngle ((k:ℝ)/n-centerHalf n) ≤ centerAngle ((k:ℝ)/n+centerHalf n) :=
    centerAngle_mono (by linarith)
  simpa [centeredCell,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hle)] using
    centerAngle_cell_weight hd.le (by linarith only [h0,hd]) (by linarith only [h1,hd])

theorem centeredCell_proximity {n k : ℕ} (hk : 0 < k) (hkn : k < n) {t : ℝ}
    (ht : t ∈ centeredCell n k) :
    |t-centerAngle ((k:ℝ)/n)| ≤ centeredRadius n := by
  have hn : 2 ≤ n := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hd : 0 < centerHalf n := by unfold centerHalf; positivity
  obtain ⟨h0,h1⟩ := centeredHalf_bounds hk hkn
  have hL := center_half_translation hn (q:=(k:ℝ)/n-centerHalf n) (by linarith) (by linarith)
  have hR := center_half_translation hn (q:=(k:ℝ)/n) (by linarith) h1
  rw [sub_add_cancel] at hL
  obtain ⟨htl,htr⟩ := ht
  exact abs_le.2 ⟨by linarith only [htl,hL],by linarith only [htr,hR]⟩

theorem centeredCell_pairwise (n : ℕ) :
    Pairwise (fun i j => Disjoint (centeredCell n i) (centeredCell n j)) := by
  have h (i j : ℕ) (hij : i<j) : Disjoint (centeredCell n i) (centeredCell n j) := by
    have hcast : (i:ℝ)+1≤j := by exact_mod_cast hij
    have hd : 2*centerHalf n=1/(n:ℝ) := by unfold centerHalf; ring
    have H := div_le_div_of_nonneg_right hcast (show (0:ℝ)≤n by positivity)
    rw [add_div,←hd] at H
    apply Set.disjoint_left.mpr
    intro t htI htJ
    have htI' : t ≤ centerAngle ((i:ℝ)/n+centerHalf n) := htI.2
    have htJ' : centerAngle ((j:ℝ)/n-centerHalf n)<t := htJ.1
    exact (not_lt_of_ge (htI'.trans (centerAngle_mono (by linarith only [H])))) htJ'
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij'|hji'
  · exact h i j hij'
  · exact (h j i hji').symm

/-- The radius normalization is exact, not just a bound by an outward cell. -/
theorem centeredRadius_integral {n : ℕ} (hn : 2 ≤ n) :
    sqrt (n:ℝ)*centeredRadius n = ∫ t in sqrt (1/2:ℝ)..1, angularMeshIntegrand (n:ℝ) t := by
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn1 : 1 < (n:ℝ) := by linarith
  let s := sqrt (n:ℝ)
  let a := sqrt (1/2:ℝ)
  let F := fun t : ℝ => s*arcsin (t/s)
  have hs : 0 < s := sqrt_pos.2 hn0
  have hs1 : 1 < s := by simpa [s] using sqrt_lt_sqrt (show 0 ≤ (1:ℝ) by norm_num) hn1
  have ha0 : 0 ≤ a := sqrt_nonneg _
  have ha1 : a ≤ 1 := by simpa [a] using sqrt_le_sqrt (show (1/2:ℝ)≤1 by norm_num)
  have hsub : Icc a 1 ⊆ Icc (0:ℝ) 1 := fun _ ht => ⟨ha0.trans ht.1,ht.2⟩
  have hd (t : ℝ) (ht : t ∈ uIcc a 1) : HasDerivAt F (angularMeshIntegrand (n:ℝ) t) t := by
    rw [uIcc_of_le ha1] at ht
    have h0 : 0 ≤ t/s := div_nonneg (ha0.trans ht.1) hs.le
    have h1 : t/s<1 := (div_lt_one hs).2 (ht.2.trans_lt hs1)
    have H := ((Real.hasDerivAt_arcsin (show t/s ≠ -1 by linarith) h1.ne).comp t
      ((hasDerivAt_id t).div_const s)).const_mul s
    convert H using 1
    · rfl
    · have he : (t/s)^2=t^2/(n:ℝ) := by rw [div_pow,show s^2=(n:ℝ) from sq_sqrt hn0.le]
      simp only [angularMeshIntegrand,he]
      field_simp [hs.ne']
  have hI := ((angularMesh_continuousOn hn1).mono hsub).intervalIntegrable_of_Icc (μ:=volume) ha1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI]
  have hA : a/s=sqrt (centerHalf n) := by
    rw [centerHalf,show (1:ℝ)/(2*(n:ℝ))=(1/2)/(n:ℝ) by ring,sqrt_div (by norm_num : 0 ≤ (1/2:ℝ))]
  have hB : 1/s=sqrt (1/(n:ℝ)) := by rw [sqrt_div (by norm_num : 0 ≤ (1:ℝ)),sqrt_one]
  change s*centeredRadius n=s*arcsin (1/s)-s*arcsin (a/s)
  rw [hA,hB,centeredRadius,centerAngle,centerAngle,mul_sub]

theorem centeredRadius_mesh {n : ℕ} (hn : 2 ≤ n) :
    sqrt (2*(n:ℝ)/π)*(2*centeredRadius n) = angularMeshError (n:ℝ) := by
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have he : sqrt (2*(n:ℝ)/π)=sqrt (2/π)*sqrt (n:ℝ) := by
    rw [show 2*(n:ℝ)/π=(2/π)*(n:ℝ) by ring,sqrt_mul (by positivity : 0 ≤ 2/π)]
  rw [angularMeshError,←centeredRadius_integral hn,he]
  ring

#print axioms centeredCell_pairwise
#print axioms centeredCell_weight_density
#print axioms centeredCell_proximity
#print axioms centeredRadius_mesh
end AgrawalIV1
