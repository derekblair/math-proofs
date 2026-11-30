
namespace AgrawalIV1
open Real BigOperators

def blockLo : ℕ → ℕ
  | 0 => 1
  | i+1 => min 54999 (blockLo i + blockLo i / 25) + 1

def blockHi (i : ℕ) : ℕ := min 54999 (blockLo i + blockLo i / 25)

set_option maxRecDepth 4096 in
theorem blockLo_finish : blockLo 210 = 55000 := by decide

private theorem blockLo_pos (i : ℕ) : 0 < blockLo i := by
  cases i <;> simp [blockLo]

private theorem block_cover_prefix (m n : ℕ) (hn : 1 ≤ n) (hm : n < blockLo m) :
    ∃ i < m, blockLo i ≤ n ∧ n ≤ blockHi i := by
  induction m with
  | zero => simp [blockLo] at hm; omega
  | succ m ih =>
    by_cases hi : n < blockLo m
    · obtain ⟨i,hi₁,hi₂,hi₃⟩ := ih hi
      exact ⟨i,by omega,hi₂,hi₃⟩
    · exact ⟨m,by omega,le_of_not_gt hi,by
        change n < blockHi m + 1 at hm
        omega⟩

/-- The 210 sample-size blocks cover every eligible positive n. -/
theorem block_cover (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 54999) :
    ∃ i < 210, blockLo i ≤ n ∧ n ≤ blockHi i :=
  block_cover_prefix 210 n hn (by rw [blockLo_finish]; omega)

def intensityCap (i : ℕ) : ℕ :=
  min (blockHi i * 2048) (min (800*4096)
    (400*4096 + ceilDivNat (640000*4096) (blockLo i)))

private theorem intensity_le_cap {i n : ℕ} {p : ℝ}
    (hL : blockLo i ≤ n) (hH : n ≤ blockHi i) (hp : 0 < p) (hp₂ : p ≤ 1/2)
    (hvar : (n:ℝ)*p*(1-p) ≤ 400) :
    (n:ℝ)*p ≤ (intensityCap i:ℝ)/4096 := by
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
  have hceil := le_ceilDivNat_mul (640000*4096) (blockLo i) (blockLo_pos i)
  have hceil' : (640000*4096:ℝ) ≤
      (ceilDivNat (640000*4096) (blockLo i):ℝ)*(blockLo i:ℝ) := by exact_mod_cast hceil
  have hd := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤640000) hL₀ hL'
  have hd' : 640000/(blockLo i:ℝ) ≤
      (ceilDivNat (640000*4096) (blockLo i):ℝ)/4096 := by
    apply (div_le_div_iff₀ hL₀ (by norm_num)).2
    exact hceil'
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<4096)).2
  unfold intensityCap
  push_cast
  apply le_min (by nlinarith)
  apply le_min (by linarith)
  linarith

noncomputable def intensityLo (j : ℕ) : ℝ := ((j-1:ℕ):ℝ)^2/4096
noncomputable def intensityHi (cap j : ℕ) : ℝ := (min (j*j) cap:ℝ)/4096

/-- The squared grid covers the positive intensity domain. Picking a
ceiling makes the top endpoint of the clipped last box valid too. -/
theorem intensity_grid_cover {cap : ℕ} {v : ℝ} (hv : 0 < v)
    (hcap : v ≤ (cap:ℝ)/4096) (h800 : cap ≤ 800*4096) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 1811 ∧ (j-1)^2 < cap ∧
      intensityLo j ≤ v ∧ v ≤ intensityHi cap j := by
  let x := 64 * sqrt v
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
  have hx2 : x^2 = 4096*v := by
    unfold x
    nlinarith [sq_sqrt hv.le]
  have hpos : 0 < x+(((j-1):ℕ):ℝ) := by positivity
  have hl : (((j-1):ℕ):ℝ)^2 < x^2 := by
    nlinarith [mul_pos (sub_pos.mpr hpv) hpos]
  have hu := pow_le_pow_left₀ hx.le hceil 2
  rw [hx2] at hl hu
  have hc : (cap:ℝ) ≤ 800*4096 := by exact_mod_cast h800
  have hjMax : j ≤ 1811 := by
    apply Nat.ceil_le.2
    have hy : x^2 < (1811:ℝ)^2 := by rw [hx2]; linarith
    norm_num
    nlinarith
  refine ⟨j,hj,hjMax,?_,?_,?_⟩
  · have h : (((j-1):ℕ):ℝ)^2 < (cap:ℝ) := by linarith
    exact_mod_cast h
  · unfold intensityLo; linarith
  · unfold intensityHi
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4096)).2
    exact le_min (by nlinarith) (by linarith)

noncomputable def rateLo (j : ℕ) : ℝ := if j=10 then 10922/65536 else (j:ℝ)/64
noncomputable def rateHi (j : ℕ) : ℝ := ((j:ℝ)+1)/64

theorem rate_grid_cover {a : ℝ} (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8) :
    ∃ j : ℕ, 10 ≤ j ∧ j ≤ 55 ∧ rateLo j ≤ a ∧ a ≤ rateHi j := by
  let n := ⌈64*a⌉₊
  let j := n-1
  have hn₀ : 11 ≤ n := by
    have h := Nat.le_ceil (64*a)
    change 64*a ≤ (n:ℝ) at h
    by_contra! hlim
    have hh : n ≤ 10 := by omega
    have hh' : (n:ℝ) ≤ 10 := by exact_mod_cast hh
    linarith
  have hn₁ : n ≤ 56 := Nat.ceil_le.2 (by norm_num; linarith)
  have hcast : (j:ℝ)=(n:ℝ)-1 := by
    dsimp [j]; rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  have hj₀ : 10 ≤ j := by dsimp [j]; omega
  have hj₁ : j ≤ 55 := by dsimp [j]; omega
  refine ⟨j,hj₀,hj₁,?_ ,?_⟩
  · unfold rateLo; split_ifs
    · linarith
    · have hh := Nat.ceil_lt_add_one (by linarith : 0≤64*a)
      change (n:ℝ)<64*a+1 at hh
      linarith
  · unfold rateHi; rw [hcast]
    have hh := Nat.le_ceil (64*a)
    change 64*a≤(n:ℝ) at hh
    linarith

#print axioms block_cover
#print axioms intensity_grid_cover
#print axioms rate_grid_cover
end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators BinomialAngularKL

noncomputable def rateBound (a : ℝ) : ℝ := 2/sqrt a-1

noncomputable def censusEnvelope (i j r : ℕ) : ℝ :=
    (∑ k ∈ Finset.range (min (blockHi i) 1599 + 1),
      selfModeCap (blockLo i) k *
      exp (-rateLo r * countKL (blockHi i:ℝ) k
        (max (intensityLo j) (min (k:ℝ) (intensityHi (intensityCap i) j))))) +
    (1/2:ℝ)^64

/-- Exact finite-index goal. No numerical result is built into this
predicate; a kernel checker will have to establish it. -/
def CensusGuard : Prop := ∀ i < 210, ∀ j : ℕ, 0 < j → j ≤ 1811 →
    (j-1)^2 < intensityCap i → ∀ r : ℕ, 10 ≤ r → r ≤ 55 →
    censusEnvelope i j r ≤ rateBound (rateHi r)

private theorem rateBound_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    rateBound b ≤ rateBound a := by
  unfold rateBound
  exact sub_le_sub_right
    (div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.2 ha) (sqrt_le_sqrt hab)) 1

/-- The exact continuous sparse middle problem reduces to the
specific finite numerical guard used by the integer census. -/
theorem middle_sparse_of_census {n : ℕ} {p a : ℝ} (hn : 0 < n) (hn' : n ≤ 54999)
    (hp : 0 < p) (hp₂ : p ≤ 1/2) (hvar : (n:ℝ)*p*(1-p) ≤ 400)
    (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8) (hguard : CensusGuard) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  obtain ⟨i,hi,hL,hH⟩ := block_cover n hn hn'
  have hLambda := intensity_le_cap hL hH hp hp₂ hvar
  have hcap : intensityCap i ≤ 800*4096 := by
    unfold intensityCap
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hcapR : (intensityCap i:ℝ) ≤ 800*4096 := by exact_mod_cast hcap
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨j,hj,hj₁,hjcap,hlo,hhi⟩ :=
    intensity_grid_cover (mul_pos hnr hp) hLambda hcap
  obtain ⟨r,hr,hr₁,hrlo,hrhi⟩ := rate_grid_cover ha ha₁
  have hN : 0 < (blockHi i:ℝ) := lt_of_lt_of_le hnr (by exact_mod_cast hH)
  have hm : min (j*j) (intensityCap i) ≤ blockHi i*2048 :=
    (min_le_right _ _).trans (by unfold intensityCap; exact min_le_left _ _)
  have hmR : (min (j*j) (intensityCap i):ℝ) ≤ (blockHi i:ℝ)*2048 := by exact_mod_cast hm
  have hupper : intensityHi (intensityCap i) j < (blockHi i:ℝ) := by
    unfold intensityHi
    linarith
  have hrl₀ : 0 ≤ rateLo r := by unfold rateLo; split_ifs <;> positivity
  have hp₁ : p < 1 := by linarith
  have hm := binomial_middle_le_block hn hL hH hp hp₁ (by linarith)
    hlo hhi hupper hrl₀ hrlo ha (by linarith)
  exact hm.trans ((hguard i hi j hj hj₁ hjcap r hr hr₁).trans
    (rateBound_antitone (by linarith) hrhi))

#print axioms middle_sparse_of_census
end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

theorem log_factorial_eq (n : ℕ) :
    log (n.factorial:ℝ) = ∑ j ∈ Finset.range n, log ((j:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      ih,Finset.sum_range_succ,Nat.cast_succ]
    ring

private theorem choose_log_eq (k l : ℕ) :
    log ((k+l).choose k:ℝ) =
      log ((k+l).factorial:ℝ) - log (k.factorial:ℝ) - log (l.factorial:ℝ) := by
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

#print axioms log_factorial_eq
#print axioms modeLogUpper_sound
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

#print axioms devExpIndex_sound
#print axioms modeMassUpper_sound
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

#print axioms censusEnvelope_le_row
#print axioms targetNumerator_sound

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

#print axioms censusEnvelope_le_rate_of_int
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

#print axioms devLowerAt_sound
end AgrawalIV1
