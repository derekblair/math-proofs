  have hu := Nat.choose_mul_factorial_mul_factorial (n:=k+l)
    (show k≤k+l by omega)
  rw [show k+l-k=l by omega] at hu
  have hcast : ((k+l).choose k:ℝ)*(k.factorial:ℝ)*(l.factorial:ℝ)=
      ((k+l).factorial:ℝ) := by exact_mod_cast hu
  have hpos : 0 < ((k+l).choose k:ℝ) := by
    exact_mod_cast (Nat.choose_pos (show k ≤ k+l by omega))
  have hh := congrArg log hcast
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hh
  linarith

theorem log_selfMode_eq {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    log (selfMode k l) =
      log ((k+l).factorial:ℝ) - log (k.factorial:ℝ) - log (l.factorial:ℝ) +
      (k:ℝ)*log (k:ℝ) + (l:ℝ)*log (l:ℝ) -
      ((k+l:ℕ):ℝ)*log ((k+l:ℕ):ℝ) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hn' : 0 < ((k+l:ℕ):ℝ) := by
    exact_mod_cast (show 0<k+l by omega)
  have hc : 0 < ((k+l).choose k:ℝ) := by
    exact_mod_cast (Nat.choose_pos (show k≤k+l by omega))
  unfold selfMode
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),choose_log_eq,
      Real.log_pow,Real.log_pow,Real.log_div hk'.ne' hn'.ne',
      Real.log_div hl'.ne' hn'.ne',Nat.cast_add]
  ring

def logFactorialScaled (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, f (j+1)

def modeLogUpper (lo hi : ℕ → ℤ) (k l : ℕ) : ℤ :=
  logFactorialScaled hi (k+l) - logFactorialScaled lo k - logFactorialScaled lo l +
    k*hi k + l*hi l - (k+l:ℕ)*lo (k+l)

/-- The external census's upper log-mass formula follows from directed
log table entries, including the accumulated factorial enclosures. -/
theorem modeLogUpper_sound (lo hi : ℕ → ℤ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hlo : ∀ j : ℕ, 0 < j → (lo j:ℝ) ≤ (2:ℝ)^40*log (j:ℝ))
    (hhi : ∀ j : ℕ, 0 < j → (2:ℝ)^40*log (j:ℝ) ≤ (hi j:ℝ)) :
    (2:ℝ)^40*log (selfMode k l) ≤ (modeLogUpper lo hi k l:ℝ) := by
  have hLF (n : ℕ) : (logFactorialScaled lo n:ℝ) ≤ (2:ℝ)^40*log (n.factorial:ℝ) := by
    unfold logFactorialScaled
    rw [log_factorial_eq,Finset.mul_sum]
    push_cast
    apply Finset.sum_le_sum
    intro j _
    exact_mod_cast hlo (j+1) (by omega)
  have hHF (n : ℕ) : (2:ℝ)^40*log (n.factorial:ℝ) ≤ (logFactorialScaled hi n:ℝ) := by
    unfold logFactorialScaled
    rw [log_factorial_eq,Finset.mul_sum]
    push_cast
    apply Finset.sum_le_sum
    intro j _
    exact_mod_cast hhi (j+1) (by omega)
  have hk' : 0 ≤ (k:ℝ) := by positivity
  have hl' : 0 ≤ (l:ℝ) := by positivity
  have hkl : 0 < k+l := by omega
  have hpK := mul_le_mul_of_nonneg_left (hhi k hk) hk'
  have hpL := mul_le_mul_of_nonneg_left (hhi l hl) hl'
  have hpN := mul_le_mul_of_nonneg_left (hlo (k+l) hkl)
    (show 0 ≤ ((k+l:ℕ):ℝ) by positivity)
  rw [log_selfMode_eq hk hl]
  unfold modeLogUpper
  push_cast
  push_cast at hpN
  linarith only [hLF k,hLF l,hHF (k+l),hpK,hpL,hpN]



end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

def rateScaled (r : ℕ) : ℕ := if r=10 then 10922 else r*1024

theorem rateLo_eq_scaled (r : ℕ) : rateLo r = (rateScaled r:ℝ)/(2:ℝ)^16 := by
  unfold rateLo rateScaled
  split_ifs <;> push_cast <;> ring

def devExpIndex (a d : ℕ) : ℕ := min 32768 ((a*d)/(2^46))

/-- Directional conversion from a lower scaled deviance to an upper
exponential-table index value. The cap only makes the bound weaker. -/
theorem devExpIndex_sound (a d : ℕ) {Y : ℝ} (hd : (d:ℝ) ≤ (2:ℝ)^40*Y) :
    exp (-((a:ℝ)/(2:ℝ)^16)*Y) ≤
      ((klExpCeil40 (devExpIndex a d):ℕ):ℝ)/(2:ℝ)^40 := by
  rw [neg_mul]
  apply klExpCeil40_sound
  have h₁ : devExpIndex a d*(2^46) ≤ a*d := by
    unfold devExpIndex
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have h₁' : (devExpIndex a d:ℝ)*(2:ℝ)^46 ≤ (a:ℝ)*(d:ℝ) := by exact_mod_cast h₁
  have h₂ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg a : (0:ℝ)≤a)
  norm_num at h₁' h₂ ⊢
  linarith

def modeIndex (u : ℤ) : ℕ := min 32768 ((-u).toNat / 2^30)

private theorem modeIndex_le (u : ℤ) (hu : u≤0) :
    (modeIndex u:ℝ)/1024 ≤ -(u:ℝ)/(2:ℝ)^40 := by
  have he := Int.toNat_of_nonneg (show 0 ≤ -u by omega)
  have hn : modeIndex u * (2^30) ≤ (-u).toNat := by
    unfold modeIndex
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have hh : (modeIndex u:ℝ)*(2:ℝ)^30 ≤ ((-u).toNat:ℝ) := by exact_mod_cast hn
  have hcast : ((-u).toNat:ℝ) = -(u:ℝ) := by exact_mod_cast he
  rw [hcast] at hh
  norm_num at hh ⊢
  linarith

private theorem selfModeCap_le_one (L k : ℕ) : selfModeCap L k ≤ 1 := by
  unfold selfModeCap
  split_ifs
  · have h := selfMode_antitone k (Nat.zero_le (L-k))
    rwa [selfMode_zero] at h
  · rfl

def modeMassUpper (lo hi : ℕ → ℤ) (L k : ℕ) : ℕ :=
  if k=0 ∨ L≤k then 2^40 else
    let u := modeLogUpper lo hi k (L-k)
    if 0≤u then 2^40 else klExpCeil40 (modeIndex u)

theorem modeMassUpper_sound (lo hi : ℕ → ℤ) (L k : ℕ)
    (hlo : ∀ j : ℕ, 0 < j → (lo j:ℝ) ≤ (2:ℝ)^40*log (j:ℝ))
    (hhi : ∀ j : ℕ, 0 < j → (2:ℝ)^40*log (j:ℝ) ≤ (hi j:ℝ)) :
    selfModeCap L k ≤ ((modeMassUpper lo hi L k:ℕ):ℝ)/(2:ℝ)^40 := by
  by_cases hk : k=0 ∨ L≤k
  · simp [modeMassUpper,hk]
    norm_num
    exact selfModeCap_le_one L k
  have hk' : 0<k := by omega
  have hl' : 0<L-k := by omega
  let u := modeLogUpper lo hi k (L-k)
  by_cases hu : 0≤u
  · simp [modeMassUpper,hk,hu,u]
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
  have hlookup := klExpCeil40_sound (modeIndex u) (modeIndex_le u (by omega))
  have hfin : selfMode k (L-k) ≤ ((klExpCeil40 (modeIndex u):ℕ):ℝ)/(2:ℝ)^40 :=
    hmode.trans (by simpa only [neg_div,neg_neg] using hlookup)
  have hle : k≤L := by omega
  simpa [selfModeCap,modeMassUpper,hk,hu,u,hle] using hfin



end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

def rowNumerator (N r : ℕ) (mass dev : ℕ → ℕ) : ℕ :=
  (∑ k ∈ Finset.range (min N 1599 + 1),
      mass k * klExpCeil40 (devExpIndex (rateScaled r) (dev k))) + 65536

/-- An arbitrary certified pair of directed arrays reduces a real
box inequality to one integer accumulator comparison. -/
theorem censusEnvelope_le_row (i j r : ℕ) (mass dev : ℕ → ℕ)
    (hmass : ∀ k ∈ Finset.range (min (blockHi i) 1599 +1),
      selfModeCap (blockLo i) k ≤ (mass k:ℝ)/(2:ℝ)^40)
    (hdev : ∀ k ∈ Finset.range (min (blockHi i) 1599 +1),
      (dev k:ℝ) ≤ (2:ℝ)^40*countKL (blockHi i:ℝ) k
        (max (intensityLo j) (min (k:ℝ) (intensityHi (intensityCap i) j)))):
    censusEnvelope i j r ≤ (rowNumerator (blockHi i) r mass dev:ℝ)/(2:ℝ)^80 := by
  let s := Finset.range (min (blockHi i) 1599 + 1)
  let g := fun k : ℕ ↦
    mass k * klExpCeil40 (devExpIndex (rateScaled r) (dev k))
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
          (klExpCeil40 (devExpIndex (rateScaled r) (dev k)):ℝ)/(2:ℝ)^40 := by
        rw [mul_div_assoc]
        exact mul_le_mul (hmass k hk) (devExpIndex_sound _ _ (hdev k hk))
          (exp_pos _).le (by positivity)
      _ = _ := by unfold g; push_cast; ring
  rw [← Finset.sum_div] at hh
  unfold censusEnvelope rowNumerator
  push_cast
  rw [add_div,show (65536:ℝ)/(2:ℝ)^80=(1/2:ℝ)^64 by norm_num]
  dsimp only [g,s] at hh
  push_cast at hh
  exact add_le_add_left hh ((1/2:ℝ)^64)

def sqrtUpperNumerator (r : ℕ) : ℕ :=
  Nat.sqrt ((r+1)*(10^30/64)) + 1

def targetNumerator (r : ℕ) : ℕ :=
  ((2*10^15-sqrtUpperNumerator r)*(2^80))/sqrtUpperNumerator r

private theorem sqrtUpperNumerator_pos (r : ℕ) : 0 < sqrtUpperNumerator r := by
  unfold sqrtUpperNumerator
  omega

theorem sqrtUpperNumerator_sound (r : ℕ) :
    sqrt (rateHi r) ≤ (sqrtUpperNumerator r:ℝ)/(10:ℝ)^15 := by
  have hn := Nat.lt_succ_sqrt' ((r+1)*(10^30/64))
  have hn' : ((r:ℝ)+1)*((10:ℝ)^30/64) < (sqrtUpperNumerator r:ℝ)^2 := by
    norm_num [sqrtUpperNumerator] at *
    exact_mod_cast hn
  have hs : sqrt (rateHi r)^2 = rateHi r := sq_sqrt (by unfold rateHi; positivity)
  have hp : 0 ≤ (sqrtUpperNumerator r:ℝ)/(10:ℝ)^15 := by positivity
  have hq : sqrt (rateHi r)^2 ≤ ((sqrtUpperNumerator r:ℝ)/(10:ℝ)^15)^2 := by
    rw [hs]
    unfold rateHi
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).2
    norm_num at hn' ⊢
    linarith
  exact (sq_le_sq₀ (sqrt_nonneg _) hp).1 hq

private theorem sqrtUpperNumerator_le {r : ℕ} (hr : r≤55) :
    sqrtUpperNumerator r ≤ 10^15 := by
  have hd : (r+1)*(10^30/64) < (10^15:ℕ)^2 := by norm_num at *; omega
  have hh : Nat.sqrt ((r+1)*(10^30/64)) < 10^15 := Nat.sqrt_lt.2 (by rwa [← pow_two])
  unfold sqrtUpperNumerator
  omega

theorem targetNumerator_sound (r : ℕ) (hr : r≤55) :
    (targetNumerator r:ℝ)/(2:ℝ)^80 ≤ rateBound (rateHi r) := by
  let t := sqrtUpperNumerator r
  have ht : 0 < (t:ℝ) := by exact_mod_cast sqrtUpperNumerator_pos r
  have hcap : t ≤ 2*10^15 := (sqrtUpperNumerator_le hr).trans (by decide)
  have hc := Nat.div_mul_le_self ((2*10^15-t)*(2^80)) t
  have hc' : (targetNumerator r:ℝ)*(t:ℝ) ≤
      ((2:ℝ)*(10:ℝ)^15-(t:ℝ))*(2:ℝ)^80 := by
    unfold targetNumerator
    push_cast [Nat.cast_sub hcap]
    exact_mod_cast hc
  have hh : (targetNumerator r:ℝ)/(2:ℝ)^80 ≤ 2/((t:ℝ)/(10:ℝ)^15)-1 := by
    apply (div_le_iff₀ (by positivity)).2
    rw [div_div_eq_mul_div,sub_mul,one_mul]
    apply (le_sub_iff_add_le).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ht).2
    norm_num at hc' ⊢
    linarith
  have hrate : 0<rateHi r := by unfold rateHi; positivity
  exact hh.trans (sub_le_sub_right (div_le_div_of_nonneg_left (by norm_num)
    (sqrt_pos.2 hrate) (sqrtUpperNumerator_sound r)) 1)




theorem censusEnvelope_le_rate_of_int (i j r : ℕ) (hr : r ≤ 55) (mass dev : ℕ → ℕ)
    (hmass : ∀ k ∈ Finset.range (min (blockHi i) 1599 +1),
      selfModeCap (blockLo i) k ≤ (mass k:ℝ)/(2:ℝ)^40)
    (hdev : ∀ k ∈ Finset.range (min (blockHi i) 1599 +1),
      (dev k:ℝ) ≤ (2:ℝ)^40*countKL (blockHi i:ℝ) k
        (max (intensityLo j) (min (k:ℝ) (intensityHi (intensityCap i) j))))
    (hcheck : rowNumerator (blockHi i) r mass dev ≤ targetNumerator r) :
    censusEnvelope i j r ≤ rateBound (rateHi r) := by
  refine (censusEnvelope_le_row i j r mass dev hmass hdev).trans ?_
  have h : (rowNumerator (blockHi i) r mass dev:ℝ) ≤ (targetNumerator r:ℝ) := by
    exact_mod_cast hcheck
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (targetNumerator_sound r hr)


end AgrawalIV1


namespace AgrawalIV1
open Real

private theorem mul_log_div_split (y m : ℝ) (hm : 0 < m) :
    y*log (y/m) = y*log y-y*log m := by
  by_cases hy : y=0
  · simp [hy]
  rw [Real.log_div hy hm.ne',mul_sub]

theorem countKL_log_expansion {N k q : ℝ} (hq : 0 < q) (hqN : q < N) :
    countKL N k q =
    k*log k+(N-k)*log (N-k)-k*log q-(N-k)*log (N-q) := by
  unfold countKL poissonDev
  rw [mul_log_div_split _ _ hq,mul_log_div_split _ _ (sub_pos.mpr hqN)]
  ring

def devLowerAt (lo : ℕ→ℤ) (N k : ℕ) (u v : ℤ) : ℕ :=
  (k*lo k + (N-k:ℕ)*lo (N-k) - k*u - (N-k:ℕ)*v).toNat

/-- Exactly the signed log calculation and nonnegative clamp in
the sparse-row integer checker. -/
theorem devLowerAt_sound (lo : ℕ→ℤ) {N k : ℕ} (hk : k≤N)
    {q : ℝ} (hq : 0<q) (hqN : q<(N:ℝ)) (u v : ℤ)
    (hlo : ∀ j : ℕ, 0 < j → (lo j:ℝ) ≤ (2:ℝ)^40*log (j:ℝ))
    (hu : (2:ℝ)^40*log q ≤ (u:ℝ))
    (hv : (2:ℝ)^40*log ((N:ℝ)-q) ≤ (v:ℝ)) :
    (devLowerAt lo N k u v:ℝ) ≤ (2:ℝ)^40*countKL (N:ℝ) k q := by
  let z : ℤ := k*lo k + (N-k:ℕ)*lo (N-k) - k*u - (N-k:ℕ)*v
  have hc : ((N-k:ℕ):ℝ)=(N:ℝ)-k := by exact Nat.cast_sub hk
  have Hlo (j : ℕ) : (j:ℝ)*(lo j:ℝ) ≤ (j:ℝ)*((2:ℝ)^40*log (j:ℝ)) := by
    by_cases hj : j=0
    · simp [hj]
    exact mul_le_mul_of_nonneg_left (hlo j (by omega)) (Nat.cast_nonneg _)
  have h₁ := Hlo k
  have h₂ := Hlo (N-k)
  have h₃ := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ k by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ ((N-k:ℕ):ℝ) by positivity)
  have hsub : (z:ℝ) ≤ (2:ℝ)^40*countKL (N:ℝ) k q := by
    rw [countKL_log_expansion hq hqN]
    dsimp [z]
    push_cast
    rw [hc]
    rw [hc] at h₂ h₄
    linarith only [h₁,h₂,h₃,h₄]
  by_cases hz : 0≤z
  · have he : (z.toNat:ℝ)=(z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
    change (z.toNat:ℝ) ≤ _
    exact he ▸ hsub
  · have he : z.toNat=0 := Int.toNat_eq_zero.mpr (by omega)
    change (z.toNat:ℝ) ≤ _
    rw [he,Nat.cast_zero]
    apply mul_nonneg (by positivity)
    exact add_nonneg (poissonDev_nonneg (by positivity) hq)
      (poissonDev_nonneg (by rw [←hc]; positivity) (sub_pos.mpr hqN))


end AgrawalIV1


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


end AgrawalIV1


namespace AgrawalIV1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem firstBlockAllRates : ∀ j r : Fin 46,
    rowFastNumerator (blockHi 0) (r.val+10) (fastCellMass 0) (cellDev 0 (j.val+1)) ≤
      targetNumerator (r.val+10) := by
  decide +kernel


end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

noncomputable def tangentLine (q a : ℝ) : ℝ := 3/q-1-a/q^3

/-- A rational tangent is below the square-root target. The proof is
the factorization t³−3t+2=(t−1)²(t+2), not differentiation. -/
theorem tangentLine_le_target {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    tangentLine q a ≤ rateBound a := by
  let s := sqrt a
  have hs : 0 < s := sqrt_pos.2 ha
  have hsq : s^2=a := sq_sqrt ha.le
  have h := mul_nonneg (sq_nonneg (s-q)) (show 0 ≤ s+2*q by positivity)
  have hf : (s-q)^2*(s+2*q)=s^3-3*q^2*s+2*q^3 := by ring
  rw [hf,pow_succ s 2,hsq] at h
  have he : tangentLine q a = (3*q^2-a)/q^3-1 := by
    unfold tangentLine
    field_simp [hq.ne']
    ring
  rw [he]
  unfold rateBound
  apply sub_le_sub_right
  apply (div_le_div_iff₀ (pow_pos hq _) hs).2
  change (3*q^2-a)*s ≤ 2*q^3
  linarith

section
variable {ι : Type*}
variable (m d : ι → ℝ)

noncomputable def rateMoment (S : Finset ι) (c a : ℝ) : ℝ :=
    (∑ k ∈ S, m k * exp (-a*d k)) + c

theorem rateMoment_chord (S : Finset ι) (c u v t : ℝ)
    (hm : ∀ k ∈ S, 0 ≤ m k) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    rateMoment m d S c ((1-t)*u+t*v) ≤ (1-t)*rateMoment m d S c u+t*rateMoment m d S c v := by
  have hx (k : ι) :
      exp (-((1-t)*u+t*v)*d k) ≤ (1-t)*exp (-u*d k)+t*exp (-v*d k) := by
    have h := convexOn_exp.2
      (show -u*d k ∈ Set.univ from Set.mem_univ _)
      (show -v*d k ∈ Set.univ from Set.mem_univ _)
      (sub_nonneg.mpr ht₁) ht (show (1-t)+t=1 by ring)
    simp only [smul_eq_mul] at h
    rwa [show (1-t)*(-u*d k)+t*(-v*d k) = -((1-t)*u+t*v)*d k by ring] at h
  have hsum :
      ∑ k ∈ S, m k * exp (-((1-t)*u+t*v)*d k) ≤
      ∑ k ∈ S, m k * ((1-t)*exp (-u*d k)+t*exp (-v*d k)) :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hx k) (hm k hk)
  have hrewrite :
      (∑ k ∈ S, m k * ((1-t)*exp (-u*d k)+t*exp (-v*d k))) =
      (1-t)*(∑ k ∈ S, m k*exp (-u*d k)) +
        t*(∑ k ∈ S, m k*exp (-v*d k)) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hrewrite] at hsum
  unfold rateMoment
  linarith only [hsum]

/-- Certify an entire closed rate interval from two numerical
comparisons against a common rational tangent. -/
theorem secant_tangent_guard (S : Finset ι) (c q u v a : ℝ)
    (hm : ∀ k ∈ S, 0 ≤ m k) (hq : 0 < q) (huv : u < v)
    (hua : u ≤ a) (hav : a ≤ v) (ha : 0 < a)
    (h₀ : rateMoment m d S c u ≤ tangentLine q u)
    (h₁ : rateMoment m d S c v ≤ tangentLine q v) :
    rateMoment m d S c a ≤ rateBound a := by
  let t := (a-u)/(v-u)
  have hvu : 0 < v-u := sub_pos.mpr huv
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hua) hvu.le
  have ht₁ : t ≤ 1 := (div_le_one hvu).2 (by linarith)
  have he : (1-t)*u+t*v=a := by
    dsimp [t]
    field_simp [hvu.ne']
    ring
  have h := rateMoment_chord m d S c u v t hm ht ht₁
  rw [he] at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht₁))
    (mul_le_mul_of_nonneg_left h₁ ht)).trans ?_)
  have hl : (1-t)*tangentLine q u+t*tangentLine q v =
      tangentLine q ((1-t)*u+t*v) := by unfold tangentLine; ring
  rw [hl,he]
  exact tangentLine_le_target hq ha
end



end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators BinomialAngularKL

def tangentNumerator (q : ℚ) (A : ℕ) : ℤ :=
  ⌊(3/q-1-((A:ℚ)/65536)/q^3)*(2:ℚ)^80⌋

theorem tangentNumerator_sound (q : ℚ) (r : ℕ) :
    (tangentNumerator q (rateScaled r):ℝ)/(2:ℝ)^80 ≤ tangentLine (q:ℝ) (rateLo r) := by
  let A := rateScaled r
  let v : ℚ := (3/q-1-((A:ℚ)/65536)/q^3)*(2:ℚ)^80
  have h : ((⌊v⌋:ℤ):ℚ) ≤ v := Int.floor_le v
  have hR : ((((⌊v⌋:ℤ):ℚ)):ℝ) ≤ (v:ℝ) := Rat.cast_le.mpr h
  dsimp only [v] at hR
  push_cast at hR
  unfold tangentNumerator tangentLine
  rw [rateLo_eq_scaled]
  apply (div_le_iff₀ (by positivity)).2
  rw [show (2:ℝ)^16=65536 by norm_num]
  simpa [A] using hR

def secantRow (i j r : ℕ) : ℕ :=
  rowFastNumerator (blockHi i) r (fastCellMass i) (cellDev i j)

noncomputable def boxRateMoment (i j : ℕ) (a : ℝ) : ℝ :=
  rateMoment (selfModeCap (blockLo i))
    (fun k : ℕ ↦ countKL (blockHi i:ℝ) k
      (max (intensityLo j) (min (k:ℝ) (intensityHi (intensityCap i) j))))
    (Finset.range (min (blockHi i) 1599 +1)) ((1/2:ℝ)^64) a

private theorem boxRate_le_tangent_of_row (i j r : ℕ) (q : ℚ)
    (hj : 0 < j) (hjcap : (j-1)^2 < intensityCap i)
    (hnum : (secantRow i j r:ℤ) ≤ tangentNumerator q (rateScaled r)) :
    boxRateMoment i j (rateLo r) ≤ tangentLine (q:ℝ) (rateLo r) := by
  change censusEnvelope i j r ≤ _
  have h := censusEnvelope_le_rowFast i j r (fastCellMass i) (cellDev i j)
    (fun k _ ↦ modeMassFast_sound censusLogLo censusLogHi (blockLo i) k
      (fun l hl ↦ (censusLog_bounds l hl).1) (fun l hl ↦ (censusLog_bounds l hl).2)) (by
        intro k hk
        have hn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact cellDev_sound i j k hj hjcap (hn.trans (min_le_left _ _)))
  have hh : (secantRow i j r:ℝ) ≤ (tangentNumerator q (rateScaled r):ℝ) := by
    exact_mod_cast hnum
  exact h.trans ((div_le_div_of_nonneg_right hh (by positivity)).trans
    (tangentNumerator_sound q r))

/-- One row at the shared rate is compared to both rational tangents. -/
def SecantGuard (q₀ q₁ : ℚ) : Prop := ∀ i < 210, ∀ j : ℕ, 0 < j → j ≤ 1811 →
    (j-1)^2 < intensityCap i →
    (secantRow i j 10:ℤ) ≤ tangentNumerator q₀ (rateScaled 10) ∧
    (secantRow i j 32:ℤ) ≤ min (tangentNumerator q₀ (rateScaled 32))
      (tangentNumerator q₁ (rateScaled 32)) ∧
    (secantRow i j 56:ℤ) ≤ tangentNumerator q₁ (rateScaled 56)

private theorem boxRate_secant (i j : ℕ) (q : ℚ) (u v a : ℝ)
    (hq : 0 < q) (huv : u < v) (hua : u ≤ a) (hav : a ≤ v) (ha : 0 < a)
    (h₀ : boxRateMoment i j u ≤ tangentLine (q:ℝ) u)
    (h₁ : boxRateMoment i j v ≤ tangentLine (q:ℝ) v) :
    boxRateMoment i j a ≤ rateBound a := by
  unfold boxRateMoment at *
  exact secant_tangent_guard _ _ _ _ _ _ _ _ (fun _ _ ↦ selfModeCap_nonneg _ _)
    (by exact_mod_cast hq) huv hua hav ha h₀ h₁

/-- Continuous sparse-middle bound from only three checked rates per
intensity box. The row proposition remains a separate computation. -/
theorem middle_sparse_of_secants {n : ℕ} {p a : ℝ} {q₀ q₁ : ℚ}
    (hn : 0 < n) (hn' : n ≤ 54999)
    (hp : 0 < p) (hp₂ : p ≤ 1/2) (hvar : (n:ℝ)*p*(1-p) ≤ 400)
    (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8)
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hguard : SecantGuard q₀ q₁) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  obtain ⟨i,hi,hL,hH⟩ := block_cover n hn hn'
  have hLambda := intensity_le_cap hL hH hp hp₂ hvar
  have hcap : intensityCap i ≤ 800*4096 := by
    unfold intensityCap
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hcapR : (intensityCap i:ℝ) ≤ 800*4096 := by exact_mod_cast hcap
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨j,hj,hj₁,hjcap,hlo,hhi⟩ := intensity_grid_cover (mul_pos hnr hp) hLambda hcap
  have hN : 0 < (blockHi i:ℝ) := lt_of_lt_of_le hnr (by exact_mod_cast hH)
  have hm : min (j*j) (intensityCap i) ≤ blockHi i*2048 :=
    (min_le_right _ _).trans (by unfold intensityCap; exact min_le_left _ _)
  have hmR : (min (j*j) (intensityCap i):ℝ) ≤ (blockHi i:ℝ)*2048 := by exact_mod_cast hm
  have hupper : intensityHi (intensityCap i) j < (blockHi i:ℝ) := by
    unfold intensityHi
    linarith
  have ha₀ : 0 < a := by linarith
  have hm := binomial_middle_le_block (a:=a) (a₀:=a) hn hL hH hp (by linarith)
    (by linarith) hlo hhi hupper ha₀.le le_rfl ha (by linarith)
  change _ ≤ boxRateMoment i j a at hm
  obtain ⟨h0,h1,h2⟩ := hguard i hi j hj hj₁ hjcap
  have hh0 := boxRate_le_tangent_of_row i j 10 q₀ hj hjcap h0
  have hh1 := boxRate_le_tangent_of_row i j 32 q₀ hj hjcap
    (h1.trans (min_le_left _ _))
  have hh1' := boxRate_le_tangent_of_row i j 32 q₁ hj hjcap
    (h1.trans (min_le_right _ _))
  have hh2 := boxRate_le_tangent_of_row i j 56 q₁ hj hjcap h2
  by_cases hh : a ≤ rateLo 32
  · exact hm.trans (boxRate_secant i j q₀ _ _ _ hq₀ (by norm_num [rateLo])
      (by norm_num [rateLo]; linarith) hh ha₀ hh0 hh1)
  · exact hm.trans (boxRate_secant i j q₁ _ _ _ hq₁ (by norm_num [rateLo])
      (le_of_not_ge hh) (by norm_num [rateLo]; linarith) ha₀ hh1' hh2)



end AgrawalIV1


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




end AgrawalIV1


namespace AgrawalIV1
open Real Stirling BigOperators

/-- Poisson probability at the empirical self-mode. -/
noncomputable def poissonMode (k : ℕ) : ℝ :=
  (k:ℝ)^k/(k.factorial:ℝ)*exp (-(k:ℝ))

private noncomputable def scaledFactorial (m : ℕ) : ℝ :=
  (m.factorial:ℝ)/(m:ℝ)^m*exp (m:ℝ)

private theorem poissonMode_nonneg (k : ℕ) : 0 ≤ poissonMode k := by
  unfold poissonMode
  positivity

private theorem scaledFactorial_pos {m : ℕ} (hm : 0 < m) : 0 < scaledFactorial m := by
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold scaledFactorial
  positivity

private theorem scaledFactorial_stirling {m : ℕ} (hm : 0 < m) :
    scaledFactorial m = stirlingSeq m * sqrt (2*(m:ℝ)) := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hs : exp (m:ℝ) = (exp 1)^m := by rw [← Real.exp_nat_mul]; simp
  unfold scaledFactorial
  rw [hs,stirlingSeq,div_pow]
  field_simp [hmr.ne']

/-- Exact factor identity, including the zero-count endpoint. -/
theorem selfMode_times_scaledFactorial (k l : ℕ) (hl : 0 < l) :
    selfMode k l * scaledFactorial l = poissonMode k * scaledFactorial (k+l) := by
  let n := k+l
  have hnr : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  have hlr : 0 < (l:ℝ) := by exact_mod_cast hl
  have hchoose : (n.choose k:ℝ)*(k.factorial:ℝ)*(l.factorial:ℝ) =
      (n.factorial:ℝ) := by
    have hh := Nat.choose_mul_factorial_mul_factorial (n:=n) (show k ≤ n by dsimp [n]; omega)
    rw [show n-k=l by dsimp [n]; omega] at hh
    exact_mod_cast hh
  have hex : exp (-(k:ℝ))*exp (n:ℝ) = exp (l:ℝ) := by
    rw [← exp_add]
    congr 1
    simp [n]
  have hpow : (n:ℝ)^n = (n:ℝ)^k*(n:ℝ)^l := by
    change (n:ℝ)^(k+l) = _
    rw [pow_add]
  calc
    _ = (n.choose k:ℝ)*(k:ℝ)^k*(l.factorial:ℝ)*exp (l:ℝ)/(n:ℝ)^n := by
      unfold selfMode scaledFactorial
      change ((n.choose k:ℝ)*((k:ℝ)/(n:ℝ))^k*((l:ℝ)/(n:ℝ))^l) *
        ((l.factorial:ℝ)/(l:ℝ)^l*exp (l:ℝ)) = _
      rw [div_pow,div_pow,hpow]
      field_simp [hlr.ne',hnr.ne']
    _ = _ := by
      unfold poissonMode scaledFactorial
      change _ = (k:ℝ)^k/(k.factorial:ℝ)*exp (-(k:ℝ)) *
        ((n.factorial:ℝ)/(n:ℝ)^n*exp (n:ℝ))
      calc
        _ = (k:ℝ)^k/(k.factorial:ℝ)*((n.factorial:ℝ)/(n:ℝ)^n) *
              exp (l:ℝ) := by
          rw [← hchoose]
          have hkf : (0:ℝ) < (k.factorial:ℝ) := by positivity
          field_simp [hkf.ne',hnr.ne']
        _ = _ := by rw [← hex]; ring

/-- Comparison with the Poisson self-mode. Stirling-sequence
monotonicity supplies the same factor as the logarithmic trapezoid
argument, without an integral. -/
theorem selfMode_le_poissonMode (k l : ℕ) (hl : 0 < l) :
    selfMode k l ≤ poissonMode k * sqrt (((k+l:ℕ):ℝ)/(l:ℝ)) := by
  let n := k+l
  have hn : 0 < n := by dsimp [n]; omega
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlr : 0 < (l:ℝ) := by exact_mod_cast hl
  have he : sqrt (2*(n:ℝ)) = sqrt (2*(l:ℝ))*sqrt ((n:ℝ)/(l:ℝ)) := by
    rw [← sqrt_mul (by positivity : (0:ℝ) ≤ 2*(l:ℝ))]
    congr 1
    field_simp [hlr.ne']
  have hs : stirlingSeq n ≤ stirlingSeq l := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    have hh := stirlingSeq'_antitone (show j ≤ j+k by omega)
    simpa [Function.comp_def,Nat.succ_eq_add_one,n,hj,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
  have hf : scaledFactorial n ≤ scaledFactorial l * sqrt ((n:ℝ)/(l:ℝ)) := by
    rw [scaledFactorial_stirling hn,scaledFactorial_stirling hl,he,mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  have hh := mul_le_mul_of_nonneg_left hf (poissonMode_nonneg k)
  rw [← selfMode_times_scaledFactorial k l hl] at hh
  apply le_of_mul_le_mul_right _ (scaledFactorial_pos hl)
  calc
    selfMode k l * scaledFactorial l ≤ poissonMode k*(scaledFactorial l*sqrt ((n:ℝ)/(l:ℝ))) := hh
    _ = _ := by ring



end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators BinomialAngularKL

/-- Finite Poisson quantity used by the written large-n certificate.
The 1,600-term head is enough for the binomial transfer. -/
noncomputable def poissonTiltedHead (q a : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 1600, poissonMode k * exp (-a*poissonDev (k:ℝ) q)

def PoissonHeadGuard : Prop :=
  ∀ q a : ℝ, 0 < q → q ≤ 800 → 1/6 ≤ a → a ≤ 7/8 →
    poissonTiltedHead q a ≤ (197/200:ℝ)*rateBound a

private theorem selfMode_le_poisson_uniform {n k : ℕ}
    (hn : 55000 ≤ n) (hk : k < 1600) :
    selfMode k (n-k) ≤ (203/200:ℝ)*poissonMode k := by
  have hkn : k < n := by omega
  have hl : 0 < n-k := by omega
  have hin := selfMode_le_poissonMode k (n-k) hl
  rw [Nat.add_sub_of_le hkn.le] at hin
  have hnr : (55000:ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (k:ℝ) ≤ 1600 := by exact_mod_cast hk.le
  have hlR : 0 < ((n-k:ℕ):ℝ) := by exact_mod_cast hl
  have hr : (n:ℝ)/((n-k:ℕ):ℝ) ≤ (203/200:ℝ)^2 := by
    apply (div_le_iff₀ hlR).2
    rw [Nat.cast_sub hkn.le]
    norm_num
    linarith
  have hs := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 203/200)] at hs
  exact hin.trans ((mul_le_mul_of_nonneg_left hs (poissonMode_nonneg k)).trans_eq (by ring))

private theorem rateBound_one_le {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    1 ≤ rateBound a := by
  unfold rateBound
  have hs := Real.sqrt_le_sqrt ha₁
  rw [Real.sqrt_one] at hs
  have ht : (2:ℝ) ≤ 2/√a := (le_div_iff₀ (sqrt_pos.2 ha)).2 (by linarith)
  linarith

/-- The entire large-sample sparse binomial range follows from a
single finite Poisson-head certificate. All transfer and discarded
binomial tail terms are part of this theorem. -/
theorem large_n_sparse_of_poissonHead {n : ℕ} {p a : ℝ}
    (hn : 55000 ≤ n) (hp : 0 < p) (hp₂ : p ≤ 1/2)
    (hvar : (n:ℝ)*p*(1-p) ≤ 400) (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8)
    (hguard : PoissonHeadGuard) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  have hn₀ : 0 < n := by omega
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn₀
  have hp₁ : p < 1 := by linarith
  have ha₀ : 0 < a := by linarith
  have haU : a ≤ 1 := by linarith
  let q := (n:ℝ)*p
  have hq₀ : 0 < q := mul_pos hnr hp
  have hqn : q < (n:ℝ) := by
    unfold q
    simpa using mul_lt_mul_of_pos_left hp₁ hnr
  have haQ : q ≤ (n:ℝ)/2 := by
    unfold q
    linarith [mul_le_mul_of_nonneg_left hp₂ hnr.le]
  have hvar' : q*(1-q/(n:ℝ)) ≤ 400 := by
    unfold q
    rw [show (n:ℝ)*p/(n:ℝ)=p by field_simp [hnr.ne']]
    exact hvar
  have hqU := (sparse_intensity_caps hnr hq₀.le haQ hvar').1
  have hP := hguard q a hq₀ hqU ha ha₁
  let f (k : ℕ) := countMass n p k * exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p))
  let S := Finset.range (n+1)
  have hs : S.filter (fun k : ℕ ↦ k < 1600) = Finset.range 1600 := by
    ext k
    simp only [S,Finset.mem_filter,Finset.mem_range]
    omega
  have hneg : S.filter (fun k : ℕ ↦ ¬ k < 1600) = S.filter (fun k : ℕ ↦ 1600 ≤ k) := by
    simp only [not_lt]
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun k : ℕ ↦ k < 1600) f
  rw [hs,hneg] at hsplit
  have htail := binomial_sparse_index_tail hn₀ hp hp₁ hqU ha haU
  have hhead : ∑ k ∈ Finset.range 1600, f k ≤ (203/200:ℝ)*poissonTiltedHead q a := by
    unfold poissonTiltedHead
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk₀ := Finset.mem_range.mp hk
    have hkn : k ≤ n := by omega
    have hkr : (k:ℝ) ≤ n := by exact_mod_cast hkn
    have h := tilted_count_eq_head (a:=a) hn₀ hkn hp hp₁
    change f k = selfMode k (n-k)*exp (-a*countKL (n:ℝ) k q) at h
    rw [h, ←mul_assoc]
    apply mul_le_mul (selfMode_le_poisson_uniform hn hk₀)
    · exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (poissonDev_le_countKL hkr hqn) (by linarith))
    · exact (exp_pos _).le
    · exact mul_nonneg (by norm_num) (poissonMode_nonneg k)
  change ∑ k ∈ S, f k ≤ _
  rw [← hsplit]
  change ∑ k ∈ S.filter (fun k : ℕ ↦ 1600 ≤ k), f k < _ at htail
  have hMain := hhead.trans (mul_le_mul_of_nonneg_left hP (by norm_num))
  have hTarget := rateBound_one_le ha₀ haU
  have hSum := add_le_add hMain htail.le
  norm_num at hSum
  linarith only [hSum,hTarget]



end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

private theorem poissonDev_increases_rate_right {y L U : ℝ} (hy : 0 ≤ y)
    (hL : 0 < L) (hyL : y ≤ L) (hLU : L ≤ U) :
    poissonDev y L ≤ poissonDev y U := by
  have hU := hL.trans_le hLU
  have h := obsLog_move hy hU hL
  have hr : 0 ≤ 1-y/L := sub_nonneg.mpr ((div_le_one hL).2 hyL)
  have he : y*(U/L-1)+L-U = (L-U)*(1-y/L) := by
    field_simp [hL.ne']
    ring
  have hn : (L-U)*(1-y/L) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hLU) hr
  unfold poissonDev
  linarith

theorem poissonDev_clamp_min {y L U q : ℝ} (hy : 0 ≤ y)
    (hq : 0 < q) (hL : L ≤ q) (hU : q ≤ U) :
    poissonDev y (max L (min y U)) ≤ poissonDev y q := by
  have hlU := hL.trans hU
  by_cases hyL : y < L
  · rw [min_eq_left (hyL.le.trans hlU),max_eq_left hyL.le]
    exact poissonDev_increases_rate_right hy (lt_of_le_of_lt hy hyL) hyL.le hL
  by_cases hUy : U < y
  · rw [min_eq_right hUy.le,max_eq_right hlU]
    exact poissonDev_decreases_left hq hU hUy.le
  rw [min_eq_left (le_of_not_gt hUy),max_eq_right (le_of_not_gt hyL),poissonDev_self]
  exact poissonDev_nonneg hy hq

def poissonCap : ℕ := 800*1024
noncomputable def poissonCellFit (j k : ℕ) : ℝ :=
  max (coarseIntensityLo j) (min (k:ℝ) (coarseIntensityHi poissonCap j))

noncomputable def poissonBox (j : ℕ) (a : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 1600, poissonMode k * exp (-a*poissonDev (k:ℝ) (poissonCellFit j k))

theorem poissonHead_le_box {j : ℕ} {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q)
    (hL : coarseIntensityLo j ≤ q) (hU : q ≤ coarseIntensityHi poissonCap j) :
    poissonTiltedHead q a ≤ poissonBox j a := by
  unfold poissonTiltedHead poissonBox
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (poissonMode_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (poissonDev_clamp_min (Nat.cast_nonneg k) hq hL hU) (by linarith))

/-- The fixed three rates and their two rational lower tangents for
the Poisson auxiliary bound, at the /32 mesh. -/
def PoissonSecantGuard : Prop := ∀ j : ℕ, 0 < j → j ≤ 906 → (j-1)^2 < poissonCap →
    poissonBox j (rateLo 10) ≤ (197/200:ℝ)*tangentLine (39/64) (rateLo 10) ∧
    poissonBox j (rateLo 32) ≤ (197/200:ℝ)*min
      (tangentLine (39/64) (rateLo 32)) (tangentLine (29/32) (rateLo 32)) ∧
    poissonBox j (rateLo 56) ≤ (197/200:ℝ)*tangentLine (29/32) (rateLo 56)

private theorem poissonBox_secant (j : ℕ) {q u v a : ℝ}
    (hq : 0 < q) (huv : u < v) (hua : u ≤ a) (hav : a ≤ v) (ha : 0 < a)
    (h₀ : poissonBox j u ≤ (197/200:ℝ)*tangentLine q u)
    (h₁ : poissonBox j v ≤ (197/200:ℝ)*tangentLine q v) :
    poissonBox j a ≤ (197/200:ℝ)*rateBound a := by
  let m := fun k : ℕ ↦ (200/197:ℝ)*poissonMode k
  let d := fun k : ℕ ↦ poissonDev (k:ℝ) (poissonCellFit j k)
  have he (x : ℝ) : rateMoment m d (Finset.range 1600) 0 x =
      (200/197:ℝ)*poissonBox j x := by
    unfold rateMoment poissonBox
    rw [add_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [m,d]
    ring
  have hm : ∀ k ∈ Finset.range 1600, 0 ≤ m k :=
    fun k _ ↦ mul_nonneg (by norm_num) (poissonMode_nonneg k)
  have h0 : rateMoment m d (Finset.range 1600) 0 u ≤ tangentLine q u := by
    rw [he]
    linarith
  have h1 : rateMoment m d (Finset.range 1600) 0 v ≤ tangentLine q v := by
    rw [he]
    linarith
  have hf := secant_tangent_guard m d (Finset.range 1600) 0 q u v a hm hq huv hua hav ha h0 h1
  rw [he] at hf
  linarith

/-- The finite, scaled three-rate guard is enough for the whole
continuous Poisson-head domain used by the large-n transfer. -/
theorem poissonHeadGuard_of_secants (h : PoissonSecantGuard) : PoissonHeadGuard := by
  intro q a hq hq₁ ha ha₁
  have hc : q ≤ (poissonCap:ℝ)/1024 := by norm_num [poissonCap]; exact hq₁
  obtain ⟨j,hj,hj₁,hjcap,hL,hU⟩ :=
    coarse_intensity_grid_cover hq hc (by norm_num [poissonCap])
  obtain ⟨h0,h1,h2⟩ := h j hj hj₁ hjcap
  have h1l := h1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 197/200))
  have h1r := h1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 197/200))
  refine (poissonHead_le_box (by linarith) hq hL hU).trans ?_
  by_cases hs : a ≤ rateLo 32
  · exact poissonBox_secant j (by norm_num) (by norm_num [rateLo])
      (by norm_num [rateLo]; linarith) hs (by linarith) h0 h1l
  · exact poissonBox_secant j (by norm_num) (by norm_num [rateLo])
      (le_of_not_ge hs) (by norm_num [rateLo]; linarith) (by linarith) h1r h2



end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

private theorem poissonMode_le_one (k : ℕ) : poissonMode k ≤ 1 := by
  have hk : 0 ≤ (k:ℝ) := by positivity
  have h := Finset.single_le_sum (s:=Finset.range (k+1))
    (f:=fun j : ℕ ↦ (k:ℝ)^j/(j.factorial:ℝ))
    (fun j _ ↦ by positivity) (Finset.mem_range.mpr (by omega : k < k+1))
  have hh := h.trans (Real.sum_le_exp_of_nonneg hk (k+1))
  unfold poissonMode
  rw [exp_neg]
  exact (mul_inv_le_iff₀ (exp_pos _)).2 (by simpa using hh)

private theorem log_poissonMode {k : ℕ} (hk : 0 < k) :
    log (poissonMode k) = (k:ℝ)*log (k:ℝ)-log (k.factorial:ℝ)-(k:ℝ) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold poissonMode
