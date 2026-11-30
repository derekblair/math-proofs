
namespace AgrawalIV1
open Real
open scoped BigOperators

noncomputable def finiteIntervalBox (L N l u : ℕ) (a : ℝ) : ℝ :=
    ∑ k ∈ Finset.range (min N 1599+1),
      selfModeCap L k * exp (-a*countKL (N:ℝ) k (poissonIntervalFit l u k))

def finiteMemoMass (L N : ℕ) : Array ℕ :=
  let f := preparedModeMass censusLogLo censusLogHi L
  Array.ofFn (n:=min N 1599+1) (fun i => f i.val)

theorem finiteMemoMass_sound (L N k : ℕ) (h : k < min N 1599 + 1) :
    selfModeCap L k ≤ (tableLookup (finiteMemoMass L N) k:ℝ)/(2:ℝ)^40 := by
  rw [finiteMemoMass,tableLookup_ofFn _ h,preparedModeMass_eq]
  exact modeMassFast_sound censusLogLo censusLogHi L k
    (fun j hj => (censusLog_bounds j hj).1) (fun j hj => (censusLog_bounds j hj).2)

def finiteIntervalWidth (l u i : ℕ) : ℕ :=
  let m := l/1024
  let d := max i m-min i m
  1+(d-3*(u.sqrt/32+1))/8

def finiteIntervalTerm (N l u r i v : ℕ) (A : Array ℕ) : ℕ :=
  (v-i)*max (tableLookup A i) (tableLookup A (v-1))*
    expFast40 (quickExpIndex (devExpIndex (rateScaled r) (finiteIntervalDev N l u i v)))

def finiteIntervalRow (N l u r : ℕ) (A : Array ℕ) : ℕ :=
  let M := min N 1599+1
  clippedBlockFold M (finiteIntervalWidth l u) (fun i v => finiteIntervalTerm N l u r i v A) M 0+65536

theorem finiteIntervalTerm_sound (L N l u r i v : ℕ) (A : Array ℕ)
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ ((tableLookup A k):ℝ)/(2:ℝ)^40)
    (hlu : l ≤ u) (hu : 0 < u) (huN : u < 1024*N) (hi : i < v) (hv : v ≤ min N 1599 + 1) :
    ∑ k ∈ Finset.Ico i v,
      selfModeCap L k*exp (-rateLo r*countKL (N:ℝ) k (poissonIntervalFit l u k))
      ≤ (finiteIntervalTerm N l u r i v A:ℝ)/(2:ℝ)^80 := by
  let b := (max (tableLookup A i) (tableLookup A (v-1)):ℝ)/(2:ℝ)^40
  let c := (expFast40 (quickExpIndex (devExpIndex (rateScaled r) (finiteIntervalDev N l u i v))):ℝ)/(2:ℝ)^40
  have hi' : i < min N 1599 + 1 := hi.trans_le hv
  have hv' : v - 1 < min N 1599 + 1 := by omega
  have hvN : v≤N+1 := hv.trans (Nat.succ_le_succ (min_le_left _ _))
  calc
    _ ≤ ∑ k ∈ Finset.Ico i v, b*c := by
      apply Finset.sum_le_sum
      intro k hk
      have hi := (Finset.mem_Ico.1 hk).1
      have hK := (Finset.mem_Ico.1 hk).2
      have hd := finiteIntervalDev_sound hlu hu huN hi hK hvN
      have hm : selfModeCap L k ≤ b := by
        apply (selfModeCap_block hi hK).trans
        apply max_le
        · exact (hA i hi').trans (div_le_div_of_nonneg_right
            (by exact_mod_cast (le_max_left (tableLookup A i) (tableLookup A (v-1)))) (by positivity))
        · exact (hA (v-1) hv').trans (div_le_div_of_nonneg_right
            (by exact_mod_cast (le_max_right (tableLookup A i) (tableLookup A (v-1)))) (by positivity))
      rw [rateLo_eq_scaled]
      exact mul_le_mul hm (quickExpUpper_sound _ _ hd) (exp_nonneg _) (by dsimp [b]; positivity)
    _ = _ := by
      rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
      unfold finiteIntervalTerm b c
      push_cast
      ring

theorem finiteIntervalBox_le_row (L N l u r : ℕ) (A : Array ℕ)
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ ((tableLookup A k):ℝ)/(2:ℝ)^40)
    (hlu : l ≤ u) (hu : 0 < u) (huN : u < 1024*N) :
    finiteIntervalBox L N l u (rateLo r)+(1/2:ℝ)^64 ≤ (finiteIntervalRow N l u r A:ℝ)/(2:ℝ)^80 := by
  let M := min N 1599+1
  have H := clippedBlockFold_sound (width:=finiteIntervalWidth l u) (M:=M) (D:=(2:ℝ)^80)
    (by positivity) (fun i v hi hv => finiteIntervalTerm_sound L N l u r i v A hA hlu hu huN hi hv)
    M 0 (Nat.sub_le _ _)
  unfold finiteIntervalBox
  rw [Nat.Ico_zero_eq_range] at H
  have hb := add_le_add H (le_refl ((1/2:ℝ)^64))
  refine hb.trans_eq ?_
  unfold finiteIntervalRow
  dsimp [M]
  push_cast
  ring

#print axioms finiteIntervalBox_le_row
end AgrawalIV1
