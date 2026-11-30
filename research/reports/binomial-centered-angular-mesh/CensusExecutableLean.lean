
namespace AgrawalIV1
open Real BigOperators

/-- Normalize a positive rational mantissa into [1,2), dividing out
the exact signed power of two. -/
def normalizeRatio (num den : ℕ) : ℕ × ℕ × ℤ :=
  let A := num*2^den.log2
  let B := den*2^num.log2
  let e := (num.log2:ℤ)-(den.log2:ℤ)
  if A < B then (2*A,B,e-1) else (A,B,e)

theorem normalizeRatio_sound {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    let (m,d,e) := normalizeRatio num den
    0 < d ∧ d ≤ m ∧ m < 2*d ∧ (num:ℝ)/(den:ℝ) = (m:ℝ)/(d:ℝ)*(2:ℝ)^e := by
  let A := num*2^den.log2
  let B := den*2^num.log2
  let e := (num.log2:ℤ)-(den.log2:ℤ)
  have hB : 0 < B := by unfold B; positivity
  have han : 2^num.log2 ≤ num := Nat.log2_self_le (by omega)
  have had : 2^den.log2 ≤ den := Nat.log2_self_le (by omega)
  have hbn : num < 2*2^num.log2 := by
    simpa only [pow_succ,Nat.mul_comm] using (Nat.lt_log2_self (n:=num))
  have hbd : den < 2*2^den.log2 := by
    simpa only [pow_succ,Nat.mul_comm] using (Nat.lt_log2_self (n:=den))
  have hAB : A < 2*B := by
    dsimp [A,B]
    calc
      _ < (2*2^num.log2)*2^den.log2 := Nat.mul_lt_mul_of_pos_right hbn (by positivity)
      _ = 2*2^den.log2*2^num.log2 := by ring
      _ ≤ 2*(den*2^num.log2) := by
        simpa only [Nat.mul_assoc] using (Nat.mul_le_mul_right (2^num.log2) (Nat.mul_le_mul_left 2 had))
  have hBA : B < 2*A := by
    dsimp [A,B]
    calc
      _ < (2*2^den.log2)*2^num.log2 := Nat.mul_lt_mul_of_pos_right hbd (by positivity)
      _ = 2*2^num.log2*2^den.log2 := by ring
      _ ≤ 2*(num*2^den.log2) := by
        simpa only [Nat.mul_assoc] using (Nat.mul_le_mul_right (2^den.log2) (Nat.mul_le_mul_left 2 han))
  have hR : (num:ℝ)/(den:ℝ) = (A:ℝ)/(B:ℝ)*(2:ℝ)^e := by
    unfold A B e
    push_cast
    rw [zpow_sub₀ (by norm_num : (2:ℝ)≠0),zpow_natCast,zpow_natCast]
    have hdR : (0:ℝ) < den := by exact_mod_cast hd
    field_simp [hdR.ne']
  unfold normalizeRatio
  change let (m,d,g) := (if A < B then (2*A,B,e-1) else (A,B,e) : ℕ × ℕ × ℤ)
    0 < d ∧ d ≤ m ∧ m < 2*d ∧ (num:ℝ)/(den:ℝ) = (m:ℝ)/(d:ℝ)*(2:ℝ)^g
  split_ifs with h
  · refine ⟨hB,hBA.le,(by omega),?_⟩
    have hz : (2:ℝ)^(e-1)=(2:ℝ)^e/2 := by
      rw [zpow_sub₀ (by norm_num : (2:ℝ)≠0),zpow_one]
    rw [hR,hz]
    push_cast
    ring
  · exact ⟨hB,le_of_not_gt h,hAB,hR⟩

def logRatScaled (num den : ℕ) : ℤ × ℤ :=
  let (m,d,e) := normalizeRatio num den
  logFixed40 (m-d) (m+d) e

/-- Executable log normalization feeds the earlier directed log lattice
without an externally supplied exponent or mantissa. -/
theorem logRatScaled_sound {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    ((logRatScaled num den).1:ℝ) ≤ (2:ℝ)^40*log ((num:ℝ)/(den:ℝ)) ∧
      (2:ℝ)^40*log ((num:ℝ)/(den:ℝ)) ≤ ((logRatScaled num den).2:ℝ) := by
  rcases he : normalizeRatio num den with ⟨m,d,e⟩
  have h := normalizeRatio_sound hn hd
  rw [he] at h
  obtain ⟨hdm,hm₀,hm₁,hm⟩ := h
  have hr : 3*(m-d) ≤ m+d := by omega
  have hpos : 0 < m+d := by omega
  have h := logFixed40_sound (m-d) (m+d) e hpos hr
  have hM : (1+((m-d:ℕ):ℝ)/((m+d:ℕ):ℝ))/
      (1-((m-d:ℕ):ℝ)/((m+d:ℕ):ℝ)) = (m:ℝ)/(d:ℝ) := by
    have hdR : (0:ℝ) < d := by exact_mod_cast hdm
    have hmR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [Nat.cast_sub hm₀,Nat.cast_add]
    have hmd : (m:ℝ)+d ≠ 0 := by positivity
    have hden : 1-((m:ℝ)-d)/((m:ℝ)+d)≠0 := by
      rw [show 1-((m:ℝ)-d)/((m:ℝ)+d)=2*(d:ℝ)/((m:ℝ)+d) by field_simp [hmd]; ring]
      positivity
    field_simp [hmd,hden,hdR.ne']
    ring
  dsimp only at h
  rw [hM,←hm] at h
  unfold logRatScaled
  rw [he]
  exact h

#print axioms normalizeRatio_sound
#print axioms logRatScaled_sound
end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

def censusLogLo (j : ℕ) : ℤ := if j=0 then 0 else (logRatScaled j 1).1
def censusLogHi (j : ℕ) : ℤ := if j=0 then 0 else (logRatScaled j 1).2

theorem censusLog_bounds (j : ℕ) (hj : 0 < j) :
    (censusLogLo j:ℝ) ≤ (2:ℝ)^40*log (j:ℝ) ∧
    (2:ℝ)^40*log (j:ℝ) ≤ (censusLogHi j:ℝ) := by
  have h := logRatScaled_sound hj (show 0 < (1:ℕ) by decide)
  simpa [censusLogLo,censusLogHi,hj.ne'] using h

def cellMass (i k : ℕ) : ℕ :=
  modeMassUpper censusLogLo censusLogHi (blockLo i) k

theorem cellMass_sound (i k : ℕ) :
    selfModeCap (blockLo i) k ≤ (cellMass i k:ℝ)/(2:ℝ)^40 :=
  modeMassUpper_sound censusLogLo censusLogHi (blockLo i) k
    (fun j hj ↦ (censusLog_bounds j hj).1) (fun j hj ↦ (censusLog_bounds j hj).2)

def devAtScaled (N k z : ℕ) : ℕ :=
  devLowerAt censusLogLo N k (logRatScaled z 4096).2
    (logRatScaled (N*4096-z) 4096).2

theorem devAtScaled_sound (N k z : ℕ) (hk : k ≤ N) (hz : 0 < z) (hzN : z < N*4096) :
    (devAtScaled N k z:ℝ) ≤ (2:ℝ)^40*countKL (N:ℝ) k ((z:ℝ)/4096) := by
  have hq : 0 < (z:ℝ)/4096 := div_pos (by exact_mod_cast hz) (by norm_num)
  have hzR : (z:ℝ) < (N:ℝ)*4096 := by exact_mod_cast hzN
  have hqN : (z:ℝ)/4096 < (N:ℝ) := (div_lt_iff₀ (by norm_num)).2 hzR
  have hU := (logRatScaled_sound hz (show 0 < (4096:ℕ) by decide)).2
  have hV := (logRatScaled_sound (show 0 < N*4096-z by omega)
    (show 0 < (4096:ℕ) by decide)).2
  have he : ((N*4096-z:ℕ):ℝ)/(4096:ℝ)=(N:ℝ)-(z:ℝ)/4096 := by
    rw [Nat.cast_sub hzN.le,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simp only [Nat.cast_ofNat] at hU hV
  rw [he] at hV
  exact devLowerAt_sound censusLogLo hk hq hqN _ _
    (fun j hj ↦ (censusLog_bounds j hj).1) hU hV

def cellLoNumerator (j : ℕ) : ℕ := (j-1)^2
def cellHiNumerator (i j : ℕ) : ℕ := min (j*j) (intensityCap i)

def cellDev (i j k : ℕ) : ℕ :=
  let l := cellLoNumerator j
  let u := cellHiNumerator i j
  if 4096*k < l then devAtScaled (blockHi i) k l else
  if u < 4096*k then devAtScaled (blockHi i) k u else 0

theorem cellDev_sound (i j k : ℕ) (hj : 0 < j) (hjcap : (j-1)^2 < intensityCap i)
    (hk : k ≤ blockHi i) :
    (cellDev i j k:ℝ) ≤ (2:ℝ)^40*countKL (blockHi i:ℝ) k
      (max (intensityLo j) (min (k:ℝ) (intensityHi (intensityCap i) j))) := by
  let l := cellLoNumerator j
  let u := cellHiNumerator i j
  have heL : intensityLo j = (l:ℝ)/4096 := by
    unfold intensityLo l cellLoNumerator
    push_cast
    rfl
  have heU : intensityHi (intensityCap i) j = (u:ℝ)/4096 := by
    unfold intensityHi u cellHiNumerator
    push_cast
    rfl
  have hlu : l ≤ u := by
    unfold l u cellLoNumerator cellHiNumerator
    apply le_min ?_ hjcap.le
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hU : u < blockHi i*4096 := by
    have hc : intensityCap i ≤ blockHi i*2048 := by unfold intensityCap; exact min_le_left _ _
    have ht : 0 < blockHi i := by omega
    have hm : u ≤ intensityCap i := min_le_right _ _
    omega
  have hu : 0 < u := by
    unfold u cellHiNumerator
    exact lt_min (Nat.mul_pos hj hj) (by omega)
  have hluR : (l:ℝ) ≤ u := by exact_mod_cast hlu
  have hluD : (l:ℝ)/4096 ≤ (u:ℝ)/4096 :=
    div_le_div_of_nonneg_right hluR (by norm_num)
  rw [heL,heU]
  unfold cellDev
  change ((if 4096*k < l then devAtScaled (blockHi i) k l else
    if u < 4096*k then devAtScaled (blockHi i) k u else 0 : ℕ):ℝ) ≤ _
  split_ifs with hL hR
  · have hLr : (4096:ℝ)*k < l := by exact_mod_cast hL
    have hL' : (k:ℝ) ≤ (l:ℝ)/4096 := (le_div_iff₀ (by norm_num)).2 (by linarith)
    rw [min_eq_left (hL'.trans hluD),max_eq_left hL']
    exact devAtScaled_sound _ _ _ hk (by omega) (hlu.trans_lt hU)
  · have hRr : (u:ℝ) < (4096:ℝ)*k := by exact_mod_cast hR
    have hR' : (u:ℝ)/4096 ≤ (k:ℝ) := (div_le_iff₀ (by norm_num)).2 (by linarith)
    rw [min_eq_right hR',max_eq_right hluD]
    exact devAtScaled_sound _ _ _ hk hu hU
  · have hLl : l ≤ 4096*k := le_of_not_gt hL
    have hRr : 4096*k ≤ u := le_of_not_gt hR
    have hLl' : (l:ℝ) ≤ (4096:ℝ)*k := by exact_mod_cast hLl
    have hRr' : (4096:ℝ)*k ≤ (u:ℝ) := by exact_mod_cast hRr
    have ha : (l:ℝ)/4096 ≤ k := (div_le_iff₀ (by norm_num)).2 (by linarith)
    have hb : (k:ℝ) ≤ (u:ℝ)/4096 := (le_div_iff₀ (by norm_num)).2 (by linarith)
    rw [min_eq_left hb,max_eq_right ha]
    simp [countKL,poissonDev_self]

/-- The exact executable check still to be verified for every row. -/
def ComputedCensusGuard : Prop := ∀ i < 210, ∀ j : ℕ, 0 < j → j ≤ 1811 →
    (j-1)^2 < intensityCap i → ∀ r : ℕ, 10 ≤ r → r ≤ 55 →
    rowNumerator (blockHi i) r (cellMass i) (cellDev i j) ≤ targetNumerator r

theorem censusGuard_of_computation (hc : ComputedCensusGuard) : CensusGuard := by
  intro i hi j hj hj₁ hcap r hr hr₁
  apply censusEnvelope_le_rate_of_int i j r hr₁ (cellMass i) (cellDev i j)
  · intro k _
    exact cellMass_sound i k
  · intro k hk
    have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact cellDev_sound i j k hj hcap (hkn.trans (min_le_left _ _))
  · exact hc i hi j hj hj₁ hcap r hr hr₁

#print axioms cellDev_sound
#print axioms censusGuard_of_computation
end AgrawalIV1


namespace AgrawalIV1
open Real

/-- Binary powering with directed upward rounding. Fuel bounds the
number of binary digits and gives structural recursion for kernel use. -/
def expBinaryUpper (s b k : ℕ) : ℕ → ℕ
  | 0 => s
  | fuel+1 =>
    let q := expBinaryUpper s b (k/2) fuel
    let v := ceilDivNat (q*q) s
    if k%2=0 then v else ceilDivNat (v*b) s

private theorem roundedProduct_sound (s u v : ℕ) (hs : 0 < s) :
    (u:ℝ)/(s:ℝ)*((v:ℝ)/(s:ℝ)) ≤ (ceilDivNat (u*v) s:ℝ)/(s:ℝ) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hn := le_ceilDivNat_mul (u*v) s hs
  have h : (u:ℝ)*(v:ℝ) ≤ (ceilDivNat (u*v) s:ℝ)*(s:ℝ) := by exact_mod_cast hn
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos hs' hs') hs']
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h hs'.le

theorem expBinaryUpper_sound (s b k fuel : ℕ) (hs : 0 < s) (hk : k < 2^fuel)
    {δ : ℝ} (hb : exp (-δ) ≤ (b:ℝ)/(s:ℝ)) :
    exp (-(k:ℝ)*δ) ≤ (expBinaryUpper s b k fuel:ℝ)/(s:ℝ) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  induction fuel generalizing k with
  | zero =>
    have hz : k=0 := by simpa using hk
    subst k
    simp [expBinaryUpper,hs'.ne']
  | succ fuel ih =>
    have hq : k/2 < 2^fuel := by rw [pow_succ] at hk; omega
    let t := expBinaryUpper s b (k/2) fuel
    let v := ceilDivNat (t*t) s
    have h := ih (k/2) hq
    have h₂ : exp (-((k/2:ℕ):ℝ)*δ)*exp (-((k/2:ℕ):ℝ)*δ) ≤ (v:ℝ)/(s:ℝ) :=
      (mul_le_mul h h (exp_pos _).le (by positivity)).trans (roundedProduct_sound s t t hs)
    rw [expBinaryUpper]
    change exp (-(k:ℝ)*δ) ≤ ((if k%2=0 then v else ceilDivNat (v*b) s : ℕ):ℝ)/(s:ℝ)
    split_ifs with hEven
    · have hc : (k:ℝ)=2*((k/2:ℕ):ℝ) := by exact_mod_cast (show k=2*(k/2) by omega)
      rw [hc,show -(2*((k/2:ℕ):ℝ))*δ=
          -((k/2:ℕ):ℝ)*δ + -((k/2:ℕ):ℝ)*δ by ring,exp_add]
      exact h₂
    · have hc : (k:ℝ)=2*((k/2:ℕ):ℝ)+1 := by
        exact_mod_cast (show k=2*(k/2)+1 by omega)
      rw [hc,show -(2*((k/2:ℕ):ℝ)+1)*δ=
          (-((k/2:ℕ):ℝ)*δ + -((k/2:ℕ):ℝ)*δ)+ -δ by ring,exp_add,exp_add]
      exact (mul_le_mul h₂ hb (exp_pos _).le (by positivity)).trans
        (roundedProduct_sound s v b hs)

def expFast40 (j : ℕ) : ℕ :=
  ceilDivNat (expBinaryUpper klExpScale klExpStep j 16) (2^16)

theorem expFast40_sound (j : ℕ) (hj : j ≤ 32768) {z : ℝ} (hz : (j:ℝ)/1024 ≤ z) :
    exp (-z) ≤ (expFast40 j:ℝ)/(2:ℝ)^40 := by
  have h := expBinaryUpper_sound klExpScale klExpStep j 16
    (by decide) (by norm_num; omega) kl_exp_step_sound
  have hn := le_ceilDivNat_mul (expBinaryUpper klExpScale klExpStep j 16) (2^16) (by decide)
  have hr : (expBinaryUpper klExpScale klExpStep j 16:ℝ) ≤
      (expFast40 j:ℝ)*(2:ℝ)^16 := by exact_mod_cast hn
  have hq : (expBinaryUpper klExpScale klExpStep j 16:ℝ)/(klExpScale:ℝ) ≤
      (expFast40 j:ℝ)/(2:ℝ)^40 := by
    norm_num [klExpScale] at *
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have he : exp (-z) ≤ exp (-(j:ℝ)*(1/1024)) := by
    apply Real.exp_le_exp.mpr
    linarith
  exact he.trans (h.trans hq)

#print axioms expFast40_sound
end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

theorem devExpIndex_fast_sound (a d : ℕ) {Y : ℝ} (hd : (d:ℝ) ≤ (2:ℝ)^40*Y) :
    exp (-((a:ℝ)/(2:ℝ)^16)*Y) ≤
      ((expFast40 (devExpIndex a d):ℕ):ℝ)/(2:ℝ)^40 := by
  rw [neg_mul]
  refine expFast40_sound (devExpIndex a d) (show devExpIndex a d ≤ 32768 from min_le_left _ _) ?_
  have h₁ : devExpIndex a d*(2^46) ≤ a*d := by
    unfold devExpIndex
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have h₁' : (devExpIndex a d:ℝ)*(2:ℝ)^46 ≤ (a:ℝ)*(d:ℝ) := by exact_mod_cast h₁
  have h₂ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg a : (0:ℝ)≤a)
  norm_num at h₁' h₂
  rw [show (2:ℝ)^16=65536 by norm_num]
  linarith only [h₁',h₂]

def modeMassFast (lo hi : ℕ → ℤ) (L k : ℕ) : ℕ :=
  if k=0 ∨ L≤k then 2^40 else
    let u := modeLogUpper lo hi k (L-k)
    if 0≤u then 2^40 else expFast40 (modeIndex u)

theorem modeMassFast_sound (lo hi : ℕ → ℤ) (L k : ℕ)
    (hlo : ∀ j : ℕ, 0 < j → (lo j:ℝ) ≤ (2:ℝ)^40*log (j:ℝ))
    (hhi : ∀ j : ℕ, 0 < j → (2:ℝ)^40*log (j:ℝ) ≤ (hi j:ℝ)) :
    selfModeCap L k ≤ ((modeMassFast lo hi L k:ℕ):ℝ)/(2:ℝ)^40 := by
  by_cases hk : k=0 ∨ L≤k
  · simp [modeMassFast,hk]
    norm_num
    exact selfModeCap_le_one L k
  have hk' : 0<k := by omega
  have hl' : 0<L-k := by omega
  let u := modeLogUpper lo hi k (L-k)
  by_cases hu : 0≤u
  · simp [modeMassFast,hk,hu,u]
    norm_num
    exact selfModeCap_le_one L k
  have hs : 0 < (2:ℝ)^40 := by positivity
  have hlog := modeLogUpper_sound lo hi hk' hl' hlo hhi
  have hce : log (selfMode k (L-k)) ≤ (u:ℝ)/(2:ℝ)^40 := by
    exact (le_div_iff₀ hs).2 (by simpa only [mul_comm] using hlog)
  have hp : 0 < selfMode k (L-k) := by
    have hkR : 0 < (k:ℝ) := by exact_mod_cast hk'
    have hlR : 0 < ((L-k:ℕ):ℝ) := by exact_mod_cast hl'
    have hch : 0 < ((k+(L-k)).choose k:ℝ) := by
      exact_mod_cast (Nat.choose_pos (show k ≤ k+(L-k) by omega))
    unfold selfMode
    positivity
  have hmode : selfMode k (L-k) ≤ exp ((u:ℝ)/(2:ℝ)^40) := by
    have h := Real.exp_le_exp.mpr hce
    rwa [exp_log hp] at h
  have hlookup := expFast40_sound (modeIndex u) (min_le_left _ _) (modeIndex_le u (by omega))
  have hfin : selfMode k (L-k) ≤ ((expFast40 (modeIndex u):ℕ):ℝ)/(2:ℝ)^40 :=
    hmode.trans (by simpa only [neg_div,neg_neg] using hlookup)
  have hle : k≤L := by omega
  simpa [selfModeCap,modeMassFast,hk,hu,u,hle] using hfin

def rowFastNumerator (N r : ℕ) (mass dev : ℕ → ℕ) : ℕ :=
  (∑ k ∈ Finset.range (min N 1599 + 1),
      mass k * expFast40 (devExpIndex (rateScaled r) (dev k))) + 65536

/-- An arbitrary certified pair of directed arrays reduces a real
box inequality to one integer accumulator comparison. -/
theorem censusEnvelope_le_rowFast (i j r : ℕ) (mass dev : ℕ → ℕ)
    (hmass : ∀ k ∈ Finset.range (min (blockHi i) 1599 +1),
      selfModeCap (blockLo i) k ≤ (mass k:ℝ)/(2:ℝ)^40)
    (hdev : ∀ k ∈ Finset.range (min (blockHi i) 1599 +1),
      (dev k:ℝ) ≤ (2:ℝ)^40*countKL (blockHi i:ℝ) k
        (max (intensityLo j) (min (k:ℝ) (intensityHi (intensityCap i) j)))):
    censusEnvelope i j r ≤ (rowFastNumerator (blockHi i) r mass dev:ℝ)/(2:ℝ)^80 := by
  let s := Finset.range (min (blockHi i) 1599 + 1)
  let g := fun k : ℕ ↦
    mass k * expFast40 (devExpIndex (rateScaled r) (dev k))
  have hh :
    ∑ k ∈ s, selfModeCap (blockLo i) k *
      exp (-rateLo r * countKL (blockHi i:ℝ) k
        (max (intensityLo j) (min (k:ℝ) (intensityHi (intensityCap i) j)))) ≤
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
  unfold censusEnvelope rowFastNumerator
  push_cast
  rw [add_div,show (65536:ℝ)/(2:ℝ)^80=(1/2:ℝ)^64 by norm_num]
  dsimp only [g,s] at hh
  push_cast at hh
  exact add_le_add_left hh ((1/2:ℝ)^64)


def fastCellMass (i k : ℕ) : ℕ :=
  modeMassFast censusLogLo censusLogHi (blockLo i) k

def FastComputedCensusGuard : Prop := ∀ i < 210, ∀ j : ℕ, 0 < j → j ≤ 1811 →
    (j-1)^2 < intensityCap i → ∀ r : ℕ, 10 ≤ r → r ≤ 55 →
    rowFastNumerator (blockHi i) r (fastCellMass i) (cellDev i j) ≤ targetNumerator r

theorem censusGuard_of_fast_computation (hc : FastComputedCensusGuard) : CensusGuard := by
  intro i hi j hj hj₁ hcap r hr hr₁
  have h := censusEnvelope_le_rowFast i j r (fastCellMass i) (cellDev i j)
    (fun k _ ↦ modeMassFast_sound censusLogLo censusLogHi (blockLo i) k
      (fun q hq ↦ (censusLog_bounds q hq).1) (fun q hq ↦ (censusLog_bounds q hq).2)) (by
        intro k hk
        have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact cellDev_sound i j k hj hcap (hkn.trans (min_le_left _ _)))
  have hiR : (rowFastNumerator (blockHi i) r (fastCellMass i) (cellDev i j):ℝ) ≤
      (targetNumerator r:ℝ) := by exact_mod_cast hc i hi j hj hj₁ hcap r hr hr₁
  exact h.trans ((div_le_div_of_nonneg_right hiR (by positivity)).trans
    (targetNumerator_sound r hr₁))

#print axioms censusGuard_of_fast_computation
end AgrawalIV1


namespace AgrawalIV1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem firstBlockAllRates : ∀ j r : Fin 46,
    rowFastNumerator (blockHi 0) (r.val+10) (fastCellMass 0) (cellDev 0 (j.val+1)) ≤
      targetNumerator (r.val+10) := by
  decide +kernel

#print axioms firstBlockAllRates
end AgrawalIV1
