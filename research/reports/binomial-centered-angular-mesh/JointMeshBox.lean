namespace AgrawalIV1.JointCover
open Real

private theorem hpiece {n : ℕ} (hn : 2 ≤ n) {t : ℝ} {v : ℚ}
    (ht : 0 ≤ t) (htv : t ≤ (v:ℝ)) (hv : v ≤ 1) :
    angularMeshIntegrand n t ≤ (recipRootHi (1-v^2/(n:ℚ)):ℝ) := by
  have hnq : (2:ℚ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℚ) < n := by linarith
  have hvq : 0 ≤ v := by exact_mod_cast ht.trans htv
  have hv2 : v^2 ≤ 1 := by simpa using pow_le_pow_left₀ hvq hv 2
  have hd : v^2/(n:ℚ) ≤ 1/2 := by
    apply (div_le_iff₀ hnpos).2
    linarith
  have hlq : (1/2:ℚ) ≤ 1-v^2/(n:ℚ) := by linarith
  apply recipRootHi_sound hlq
  push_cast
  have h := div_le_div_of_nonneg_right (pow_le_pow_left₀ ht htv 2) (show (0:ℝ) ≤ n by positivity)
  linarith

theorem hRat_sound {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    angularMeshError n ≤ (hRat m:ℝ) := by
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  refine (angularMeshError_antitone (by linarith : 1 < (m:ℝ)) hmn').trans ?_
  let v := sqrt (1/2:ℝ)
  let d := (1-v)/4
  let p1 : ℚ := (3*halfRootHi+1)/4
  let p2 : ℚ := (2*halfRootHi+2)/4
  let p3 : ℚ := (halfRootHi+3)/4
  let e0 : ℚ := recipRootHi (1-1/(2*(m:ℚ)))
  let e1 : ℚ := recipRootHi (1-1/(m:ℚ))
  let i1 : ℚ := recipRootHi (1-p1^2/m)
  let i2 : ℚ := recipRootHi (1-p2^2/m)
  let i3 : ℚ := recipRootHi (1-p3^2/m)
  have hv0 : 0 ≤ v := sqrt_nonneg _
  have hvv : v^2=1/2 := sq_sqrt (by norm_num)
  have hv1 : v ≤ 1 := (sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hvL : (halfRootLo:ℝ) ≤ v := by
    unfold halfRootLo v
    push_cast
    exact (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hvU : v ≤ (halfRootHi:ℝ) := by
    unfold halfRootHi v
    push_cast
    exact (sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  have h1 : v+d ≤ (p1:ℝ) := by dsimp [p1,d]; push_cast; linarith
  have h2 : v+2*d ≤ (p2:ℝ) := by dsimp [p2,d]; push_cast; linarith
  have h3 : v+3*d ≤ (p3:ℝ) := by dsimp [p3,d]; push_cast; linarith
  have hi1 : angularMeshIntegrand m (v+d) ≤ (i1:ℝ) :=
    hpiece hm (by linarith) h1 (by norm_num [p1,halfRootHi])
  have hi2 : angularMeshIntegrand m (v+2*d) ≤ (i2:ℝ) :=
    hpiece hm (by linarith) h2 (by norm_num [p2,halfRootHi])
  have hi3 : angularMeshIntegrand m (v+3*d) ≤ (i3:ℝ) :=
    hpiece hm (by linarith) h3 (by norm_num [p3,halfRootHi])
  have he1 : angularMeshIntegrand m 1 ≤ (e1:ℝ) := by
    simpa [e1] using hpiece hm (t:=1) (v:=1) (by norm_num) (by norm_num) le_rfl
  have he0 : angularMeshIntegrand m v ≤ (e0:ℝ) := by
    have hmQ : (2:ℚ) ≤ m := by exact_mod_cast hm
    have hmQ0 : (0:ℚ) < m := by linarith
    have hq : (1/2:ℚ) ≤ 1-1/(2*(m:ℚ)) := by
      have h := (div_le_iff₀ (show (0:ℚ)<2*(m:ℚ) by positivity)).2
        (show (1:ℚ) ≤ (1/2)*(2*(m:ℚ)) by linarith)
      linarith
    unfold angularMeshIntegrand
    apply recipRootHi_sound hq
    push_cast
    rw [hvv]
    ring_nf
    exact le_rfl
  have hB : 0 ≤ (e0:ℝ)+(e1:ℝ)+2*((i1:ℝ)+(i2:ℝ)+(i3:ℝ)) := by
    have NN (q : ℚ) : 0 ≤ (recipRootHi q:ℝ) := by
      unfold recipRootHi rootLo
      push_cast
      positivity
    exact add_nonneg (add_nonneg (NN _) (NN _)) (mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (NN _) (NN _)) (NN _)))
  have hT := angularMeshError_four_panel (n:=(m:ℝ)) (by linarith)
  change angularMeshError m ≤ sqrt (2/π)*d*(angularMeshIntegrand m v +
    2*angularMeshIntegrand m (v+d)+2*angularMeshIntegrand m (v+2*d)+
    2*angularMeshIntegrand m (v+3*d)+angularMeshIntegrand m 1) at hT
  have hC : sqrt π/3 ≤ (meshCap:ℝ) := by
    unfold meshCap
    push_cast
    apply (div_le_iff₀ (by norm_num)).2
    apply (sqrt_le_iff).2
    exact ⟨by norm_num,by linarith [Real.pi_lt_d20]⟩
  unfold hRat
  rw [Rat.cast_min]
  apply le_min ((angularMeshError_le_uniform hm).trans hC)
  change _ ≤ ((kernelScale*(1-halfRootLo)*(e0+e1+2*(i1+i2+i3))/4:ℚ):ℝ)
  push_cast
  have hD : d ≤ (1-(halfRootLo:ℝ))/4 := by dsimp [d]; linarith
  have hs : sqrt (2/π)*d ≤ (kernelScale:ℝ)*((1-(halfRootLo:ℝ))/4) :=
    (mul_le_mul_of_nonneg_right kernel_scale_real hd).trans
      (mul_le_mul_of_nonneg_left hD (by unfold kernelScale; positivity))
  have X := hT.trans (mul_le_mul_of_nonneg_left
    (show angularMeshIntegrand m v + 2*angularMeshIntegrand m (v+d) +
      2*angularMeshIntegrand m (v+2*d)+2*angularMeshIntegrand m (v+3*d)+
      angularMeshIntegrand m 1 ≤ (e0:ℝ)+(e1:ℝ)+2*((i1:ℝ)+(i2:ℝ)+(i3:ℝ)) by
      linarith only [he0,he1,hi1,hi2,hi3]) (by positivity))
  exact (X.trans (mul_le_mul_of_nonneg_right hs hB)).trans_eq (by ring)

#print axioms hRat_sound
end AgrawalIV1.JointCover
