module

public import Init

/-!
  #5 `KGLow.Staircase_Arith`: Pure `Init` arithmetic engine for Route R1 (`PROOF_R1.md` §§1.1, 7).
  Defines `threshR1` (`f(k)`), proves strict-deficit bounds (`Lemma 7.1`), `b = 0` margin
  (`Subcase 1b`), unified stability reduction (`Lemma 7.2`), and exact SOS / concavity identities
  for `Subcase 2a` (`Lemma 7.3`) and `Subcase 2b` (`Lemma 7.4`, all three regimes with `E1` fixes).
-/

namespace KGLow

@[expose] public section

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hnn : 0 ≤ -x := Int.neg_nonneg.mpr h
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    exact hsq ▸ Int.mul_nonneg hnn hnn

/-- Lowered general-`k` maximum-degree threshold `f(k)` for Route R1:
`4k - 2` for `k ≤ 9`, and `⌊22k / 5⌋ - 4` for `k ≥ 10`. -/
def threshR1 (k : Nat) : Nat :=
  if k ≤ 9 then 4 * k - 2 else 22 * k / 5 - 4

theorem threshR1_eq_4k_sub_2 {k : Nat} (hk : k ≤ 9) : threshR1 k = 4 * k - 2 :=
  if_pos hk

theorem threshR1_eq_22k_div_5 {k : Nat} (_hk : 10 ≤ k) : threshR1 k = 22 * k / 5 - 4 :=
  if_neg (by omega)

theorem four_mul_sub_two_le_threshR1 {k : Nat} (_hk : 3 ≤ k) : 4 * k - 2 ≤ threshR1 k := by
  unfold threshR1
  split <;> omega

theorem five_mul_threshR1_ge {k : Nat} (hk : 10 ≤ k) : 22 * k - 24 ≤ 5 * threshR1 k := by
  rw [threshR1_eq_22k_div_5 hk]
  omega

theorem threshR1_le_max {k : Nat} : threshR1 k ≤ max (4 * k - 2) (22 * k / 5 - 4) := by
  unfold threshR1
  split
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

/-- **Lemma 7.1 (Strict-Deficit Branch):** when `0 ≤ T ≤ k - 2` and `|U| ≤ k - 1`,
`|U|*Δ + T*(2T + 1) + (Δ - f(k)) + (8k - 7) ≤ (2k - 1)*(Δ - k + 1)`. -/
theorem lemma7_1_strict_deficit {k Δ T u : Nat} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ)
    (hT : T ≤ k - 2) (hu : u ≤ k - 1) :
    u * Δ + T * (2 * T + 1) + (Δ - threshR1 k) + (8 * k - 7) ≤ (2 * k - 1) * (Δ - k + 1) := by
  have h4_th : 4 * k - 2 ≤ threshR1 k := four_mul_sub_two_le_threshR1 hk
  have h4 : 4 * k - 2 ≤ Δ := Nat.le_trans h4_th hΔ
  have huΔ : u * Δ ≤ (k - 1) * Δ := Nat.mul_le_mul_right Δ hu
  have hTT : T * (2 * T + 1) ≤ (k - 2) * (2 * (k - 2) + 1) :=
    Nat.mul_le_mul hT (by omega)
  have hid2 : (((k : Int) - 1) * Δ + ((k : Int) - 2) * (2 * (k : Int) - 3) +
      (k : Int) * ((Δ : Int) - (4 * (k : Int) - 2)) + (8 * (k : Int) - 7)) =
      (2 * (k : Int) - 1) * ((Δ : Int) - k + 1) := by
    grind
  have hc1 : (((k - 1) * Δ : Nat) : Int) = ((k : Int) - 1) * (Δ : Int) := by
    rw [Int.natCast_mul]; congr 1; omega
  have hc2 : (((k - 2) * (2 * (k - 2) + 1) : Nat) : Int) = ((k : Int) - 2) * (2 * (k : Int) - 3) := by
    rw [Int.natCast_mul]; congr 1 <;> omega
  have hc3 : (((2 * k - 1) * (Δ - k + 1) : Nat) : Int) = (2 * (k : Int) - 1) * ((Δ : Int) - k + 1) := by
    rw [Int.natCast_mul]; congr 1 <;> omega
  have hs : (0 : Int) ≤ (Δ : Int) - (4 * (k : Int) - 2) := by omega
  have hk_s : (Δ : Int) - (4 * (k : Int) - 2) ≤ (k : Int) * ((Δ : Int) - (4 * (k : Int) - 2)) := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ k) hs
    simpa using this
  have hle_sum : ((u * Δ + T * (2 * T + 1) + (Δ - threshR1 k) + (8 * k - 7) : Nat) : Int) ≤
      (2 * (k : Int) - 1) * ((Δ : Int) - k + 1) := by
    omega
  rw [← hc3] at hle_sum
  exact Int.ofNat_le.mp hle_sum

/-- Base lower bound `(2dΔ - d(4k - 3 - d) - 2d(2d + 1) + 2 - 2δ)` in `Int`. -/
def baseZ (k Δ δ d : Int) : Int :=
  2 * d * Δ - d * (4 * k - 3 - d) - 2 * d * (2 * d + 1) + 2 - 2 * δ

def betaIZ (k Δ d j : Int) : Int := Δ - 3 * k + 3 + d - 2 * j
def betaIIZ (k Δ d : Int) : Int := Δ - 4 * k + 5 + d
def betaStarZ (k Δ d j : Int) : Int := max (betaIZ k Δ d j) (betaIIZ k Δ d)

def lowerZ (k Δ δ d b j : Int) : Int :=
  2 * betaStarZ k Δ d j * (b + j) + baseZ k Δ δ d

def Q1AZ (k Δ₀ d b j : Int) : Int :=
  2 * betaIZ k Δ₀ d j * (b + j) + baseZ k Δ₀ 0 d - (d + b) * (2 * k - 2 - d - b)

def Q1BZ (k Δ₀ d b j : Int) : Int :=
  2 * betaIIZ k Δ₀ d * (b + j) + baseZ k Δ₀ 0 d - (d + b) * (2 * k - 2 - d - b)

/-- `2 * Q1B` parametrized by `twoJ = 2 * j` (also represents `Q1B^end` when `twoJ = k - 2`). -/
def twoQ1BOfTwoJ (k Δ₀ d b twoJ : Int) : Int :=
  2 * betaIIZ k Δ₀ d * (2 * b + twoJ) + 2 * baseZ k Δ₀ 0 d - 2 * (d + b) * (2 * k - 2 - d - b)

theorem twoQ1BOfTwoJ_eq (k Δ₀ d b j : Int) :
    twoQ1BOfTwoJ k Δ₀ d b (2 * j) = 2 * Q1BZ k Δ₀ d b j := by
  unfold twoQ1BOfTwoJ Q1BZ; grind

/-- **Subcase 1b (`b = 0, 1 ≤ d ≤ k - 1`):** `baseZ k Δ δ d - d * (2k - 2 - d) ≥ d + 2 ≥ 3`. -/
theorem b0_ham_margin {k Δ₀ s Δ δ d : Int} (_hk : 3 ≤ k) (hΔ0 : 4 * k - 2 ≤ Δ₀) (hs : 0 ≤ s)
    (hΔ : Δ = Δ₀ + s) (hd1 : 1 ≤ d) (hd : d ≤ k - 1) (hδ : δ = 0 ∨ δ = s) :
    d * (2 * k - 2 - d) + 3 ≤ baseZ k Δ δ d := by
  have hsD : 0 ≤ Δ₀ - (4 * k - 2) := by omega
  have hid0 : baseZ k Δ₀ 0 d - d * (2 * k - 2 - d) =
      2 * (d * (Δ₀ - (4 * k - 2))) + d * (2 * (k - d) - 1) + 2 := by
    unfold baseZ; grind
  have hshift : baseZ k Δ δ d - baseZ k Δ₀ 0 d = 2 * (d * s - δ) := by
    subst hΔ; unfold baseZ; grind
  have hds : 0 ≤ d * s - δ := by
    rcases hδ with h0 | hEq
    · rw [h0]; have := Int.mul_nonneg (by omega : 0 ≤ d) hs; omega
    · rw [hEq]; have := Int.mul_le_mul_of_nonneg_right hd1 hs; simpa using Int.sub_nonneg.mpr this
  have hp1 : 0 ≤ d * (Δ₀ - (4 * k - 2)) := Int.mul_nonneg (by omega) hsD
  have hp2 : 1 ≤ d * (2 * (k - d) - 1) := by
    have hkd : 1 ≤ 2 * (k - d) - 1 := by omega
    exact Int.le_trans (by omega) (Int.mul_le_mul hd1 hkd (by omega) (by omega))
  omega

/-- **Unified Stability Reduction (Lemma 7.2):** `lowerZ k Δ₀ 0 d b j ≤ lowerZ k (Δ₀ + s) δ d b j`
for both Mode A1 (`δ = 0`) and Mode Stab (`δ = s`), whenever `b ≥ 1, j ≥ 0, d ≥ 0, s ≥ 0`. -/
theorem stability_shift_ge {k Δ₀ s δ d b j : Int} (hs : 0 ≤ s) (hb : 1 ≤ b) (hj : 0 ≤ j)
    (hd : 0 ≤ d) (hδ : δ = 0 ∨ δ = s) :
    lowerZ k Δ₀ 0 d b j ≤ lowerZ k (Δ₀ + s) δ d b j := by
  have hβ : betaStarZ k (Δ₀ + s) d j = betaStarZ k Δ₀ d j + s := by
    unfold betaStarZ betaIZ betaIIZ
    omega
  have hdiff : lowerZ k (Δ₀ + s) δ d b j - lowerZ k Δ₀ 0 d b j =
      2 * (s * (b + j + d) - δ) := by
    unfold lowerZ baseZ at *
    rw [hβ]
    grind
  have hnonneg : 0 ≤ s * (b + j + d) - δ := by
    rcases hδ with h0 | hEq
    · rw [h0]; have := Int.mul_nonneg hs (by omega : 0 ≤ b + j + d); omega
    · rw [hEq]; have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ b + j + d) hs
      simpa using Int.sub_nonneg.mpr this
  omega

/-- **Lemma 7.3 (Subcase 2a, `m ≤ 2`):** `lowerZ k Δ₀ 0 d b j ≥ 18 > 2 ≥ n*(n* - 1)`. -/
theorem lemma7_3_subcase2a {k Δ₀ d b j : Int} (hk : 3 ≤ k) (hΔ0 : 4 * k - 2 ≤ Δ₀)
    (hd0 : 0 ≤ d) (hdk : d ≤ k - 1) (hb1 : 1 ≤ b)
    (hm2 : 2 * k - 1 - d - b ≤ 2) (hj0 : 0 ≤ j) (hjm : j ≤ 2 * k - 1 - d - b) :
    (2 * k - 1 - d - b - j) * (2 * k - 2 - d - b - j) ≤ 2 ∧ 18 ≤ lowerZ k Δ₀ 0 d b j := by
  constructor
  · have hcases : 2 * k - 1 - d - b - j = 0 ∨ 2 * k - 1 - d - b - j = 1 ∨
        2 * k - 1 - d - b - j = 2 := by omega
    rcases hcases with h | h | h
    · rw [h, show 2 * k - 2 - d - b - j = -1 by omega]; decide
    · rw [h, show 2 * k - 2 - d - b - j = 0 by omega]; decide
    · rw [h, show 2 * k - 2 - d - b - j = 1 by omega]; decide
  · let sD := Δ₀ - (4 * k - 2)
    let sm := 2 - (2 * k - 1 - d - b)
    have hsD : 0 ≤ sD := by omega
    have hsm : 0 ≤ sm := by omega
    have hlow : 2 * (betaIIZ k Δ₀ d * (b + j)) + baseZ k Δ₀ 0 d ≤ lowerZ k Δ₀ 0 d b j := by
      unfold lowerZ betaStarZ
      rw [Int.mul_assoc]
      have hle : betaIIZ k Δ₀ d ≤ max (betaIZ k Δ₀ d j) (betaIIZ k Δ₀ d) := Int.le_max_right _ _
      have hmul := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ b + j)
      omega
    have hid : 2 * (betaIIZ k Δ₀ d * (b + j)) + baseZ k Δ₀ 0 d - 2 =
        2 * (sD * (2 * k - 3 + sm + j)) + 2 * ((j + sm) * (d + 3)) +
          5 * (d * (k - 1 - d)) + 3 * (d * (k - 3)) + (k - 1 - d) + 11 * (k - 3) + 16 := by
      unfold betaIIZ baseZ
      dsimp only [sD, sm]
      grind
    have hp1 : 0 ≤ sD * (2 * k - 3 + sm + j) := Int.mul_nonneg hsD (by omega)
    have hp2 : 0 ≤ (j + sm) * (d + 3) := Int.mul_nonneg (by omega) (by omega)
    have hp3 : 0 ≤ d * (k - 1 - d) := Int.mul_nonneg hd0 (by omega)
    have hp4 : 0 ≤ d * (k - 3) := Int.mul_nonneg hd0 (by omega)
    omega

/-- **Sublemma 7.4.0 (Exact Concavity Identity for `Q1A`):**
`2(k - 2) Q1A(j) = 2(k - 2 - 2j) Q1A(0) + (2j) Q1B^end + 4(k - 2) j (k - 2 - 2j)`. -/
theorem sublemma7_4_0_concavity (k Δ₀ d b j : Int) :
    2 * (k - 2) * Q1AZ k Δ₀ d b j =
      2 * (k - 2 - 2 * j) * Q1AZ k Δ₀ d b 0 + (2 * j) * twoQ1BOfTwoJ k Δ₀ d b (k - 2) +
        4 * (k - 2) * j * (k - 2 - 2 * j) := by
  unfold Q1AZ twoQ1BOfTwoJ betaIZ betaIIZ baseZ
  grind

private theorem regimeI_twoQ1B_ge {k Δ₀ d b twoJ : Int} (hk3 : 3 ≤ k) (hk8 : k ≤ 8)
    (hsD : 0 ≤ Δ₀ - (4 * k - 2)) (hd0 : 0 ≤ d) (hdk : d ≤ k - 1) (hb1 : 1 ≤ b)
    (hJ : k - 2 ≤ twoJ) :
    8 ≤ twoQ1BOfTwoJ k Δ₀ d b twoJ := by
  let sD := Δ₀ - (4 * k - 2)
  let sJ := twoJ - (k - 2)
  have hsJ : 0 ≤ sJ := by omega
  have hid : twoQ1BOfTwoJ k Δ₀ d b twoJ =
      sD * (4 * b + 4 * d + 2 * k + 2 * sJ - 4) + sJ * (2 * d + 6) +
        2 * ((b - (k - 4)) * (b - (k - 4))) + 8 * (b * d) +
        4 * (d * (k - 1 - d)) + 2 * (d * (k - 1)) + 2 * ((k - 3) * (8 - k)) + 8 := by
    unfold twoQ1BOfTwoJ betaIIZ baseZ
    dsimp only [sD, sJ]
    grind
  have hp1 : 0 ≤ sD * (4 * b + 4 * d + 2 * k + 2 * sJ - 4) := Int.mul_nonneg hsD (by omega)
  have hp2 : 0 ≤ sJ * (2 * d + 6) := Int.mul_nonneg hsJ (by omega)
  have hp3 : 0 ≤ (b - (k - 4)) * (b - (k - 4)) := int_sq_nonneg _
  have hp4 : 0 ≤ b * d := Int.mul_nonneg (by omega) hd0
  have hp5 : 0 ≤ d * (k - 1 - d) := Int.mul_nonneg hd0 (by omega)
  have hp6 : 0 ≤ d * (k - 1) := Int.mul_nonneg hd0 (by omega)
  have hp7 : 0 ≤ (k - 3) * (8 - k) := Int.mul_nonneg (by omega) (by omega)
  omega

private theorem regimeI_Q1A0_ge {k Δ₀ d b : Int} (_hk3 : 3 ≤ k) (hΔ : 4 * k - 2 ≤ Δ₀)
    (hd0 : 0 ≤ d) (hdk : d ≤ k - 1) (hb1 : 1 ≤ b) :
    2 ≤ Q1AZ k Δ₀ d b 0 := by
  let sD := Δ₀ - (4 * k - 2)
  have hsD : 0 ≤ sD := by omega
  have hid : Q1AZ k Δ₀ d b 0 =
      2 * (sD * (b + d)) + b * b + 4 * (b * d) + 4 * b + 2 * (d * (k - 1 - d)) + d + 2 := by
    unfold Q1AZ betaIZ baseZ
    dsimp only [sD]
    grind
  have hp1 : 0 ≤ sD * (b + d) := Int.mul_nonneg hsD (by omega)
  have hp2 : 0 ≤ b * b := int_sq_nonneg b
  have hp3 : 0 ≤ b * d := Int.mul_nonneg (by omega) hd0
  have hp4 : 0 ≤ d * (k - 1 - d) := Int.mul_nonneg hd0 (by omega)
  omega

private theorem regimeII_twoQ1B_ge {Δ₀ d b twoJ : Int} (hΔ : 34 ≤ Δ₀) (hd0 : 0 ≤ d) (hd8 : d ≤ 8)
    (hb1 : 1 ≤ b) (hJ : 8 ≤ twoJ) :
    2 ≤ twoQ1BOfTwoJ 9 Δ₀ d b twoJ := by
  let sD := Δ₀ - 34
  let sJ := twoJ - 7
  have hsD : 0 ≤ sD := by omega
  have hsJ : 1 ≤ sJ := by omega
  have hid : twoQ1BOfTwoJ 9 Δ₀ d b twoJ =
      sD * (4 * b + 4 * d + 14 + 2 * sJ) + 2 * (d * sJ) + 2 * ((b - 5) * (b - 5)) +
        8 * (b * d) + 4 * (d * (8 - d)) + 16 * d + (6 * sJ - 4) := by
    unfold twoQ1BOfTwoJ betaIIZ baseZ
    dsimp only [sD, sJ]
    grind
  have hp1 : 0 ≤ sD * (4 * b + 4 * d + 14 + 2 * sJ) := Int.mul_nonneg hsD (by omega)
  have hp2 : 0 ≤ d * sJ := Int.mul_nonneg hd0 (by omega)
  have hp3 : 0 ≤ (b - 5) * (b - 5) := int_sq_nonneg _
  have hp4 : 0 ≤ b * d := Int.mul_nonneg (by omega) hd0
  have hp5 : 0 ≤ d * (8 - d) := Int.mul_nonneg hd0 (by omega)
  omega

private theorem regimeII_Q1A3_ge {Δ₀ d b : Int} (hΔ : 34 ≤ Δ₀) (hd0 : 0 ≤ d) (hd8 : d ≤ 8)
    (hb1 : 1 ≤ b) :
    10 ≤ Q1AZ 9 Δ₀ d b 3 := by
  let sD := Δ₀ - 34
  have hsD : 0 ≤ sD := by omega
  have hid : Q1AZ 9 Δ₀ d b 3 =
      2 * (sD * (b + d + 3)) + (b - 4) * (b - 4) + 4 * (b * d) + 2 * (d * (8 - d)) + 7 * d + 10 := by
    unfold Q1AZ betaIZ baseZ
    dsimp only [sD]
    grind
  have hp1 : 0 ≤ sD * (b + d + 3) := Int.mul_nonneg hsD (by omega)
  have hp2 : 0 ≤ (b - 4) * (b - 4) := int_sq_nonneg _
  have hp3 : 0 ≤ b * d := Int.mul_nonneg (by omega) hd0
  have hp4 : 0 ≤ d * (8 - d) := Int.mul_nonneg hd0 (by omega)
  omega

private theorem regimeIII_twoQ1B_ge {k Δ₀ d b twoJ : Int} (hk10 : 10 ≤ k) (hΔ : 22 * k - 24 ≤ 5 * Δ₀)
    (hd0 : 0 ≤ d) (hdk : d ≤ k - 1) (hb1 : 1 ≤ b) (hJ : k - 2 ≤ twoJ) :
    1256 ≤ 50 * twoQ1BOfTwoJ k Δ₀ d b twoJ := by
  let sD := 5 * Δ₀ - (22 * k - 24)
  let sJ := twoJ - (k - 2)
  have hsD : 0 ≤ sD := by omega
  have hsJ : 0 ≤ sJ := by omega
  have hid : 50 * twoQ1BOfTwoJ k Δ₀ d b twoJ =
      20 * (sD * (2 * b + 2 * d + k - 2 + sJ)) + 10 * (sJ * (10 * d + 4 * k + 2)) +
        (10 * b - 6 * k + 12) * (10 * b - 6 * k + 12) + 4 * (k * k) + 84 * k + 16 +
        400 * (b * d) + 20 * (d * (19 * k - 10 * d - 43)) := by
    unfold twoQ1BOfTwoJ betaIIZ baseZ
    dsimp only [sD, sJ]
    grind
  have hp1 : 0 ≤ sD * (2 * b + 2 * d + k - 2 + sJ) := Int.mul_nonneg hsD (by omega)
  have hp2 : 0 ≤ sJ * (10 * d + 4 * k + 2) := Int.mul_nonneg hsJ (by omega)
  have hp3 : 0 ≤ (10 * b - 6 * k + 12) * (10 * b - 6 * k + 12) := int_sq_nonneg _
  have hk2 : 100 ≤ k * k := Int.mul_le_mul hk10 hk10 (by omega) (by omega)
  have hp4 : 0 ≤ b * d := Int.mul_nonneg (by omega) hd0
  have hp5 : 0 ≤ d * (19 * k - 10 * d - 43) := Int.mul_nonneg hd0 (by omega)
  omega

private theorem regimeIII_Q1A0_ge {k Δ₀ d b : Int} (hk10 : 10 ≤ k) (hΔ : 22 * k - 24 ≤ 5 * Δ₀)
    (hd0 : 0 ≤ d) (hdk : d ≤ k - 1) (hb1 : 1 ≤ b) :
    2 ≤ Q1AZ k Δ₀ d b 0 := by
  let sD := 5 * Δ₀ - (22 * k - 24)
  have hsD : 0 ≤ sD := by omega
  have hid : 5 * Q1AZ k Δ₀ d b 0 =
      2 * (sD * (b + d)) + 5 * (b * b) + 20 * (b * d) + 4 * (b * (k - 2)) +
        d * (14 * k - 10 * d - 33) + 10 := by
    unfold Q1AZ betaIZ baseZ
    dsimp only [sD]
    grind
  have hp1 : 0 ≤ sD * (b + d) := Int.mul_nonneg hsD (by omega)
  have hp2 : 0 ≤ b * b := int_sq_nonneg b
  have hp3 : 0 ≤ b * d := Int.mul_nonneg (by omega) hd0
  have hp4 : 0 ≤ b * (k - 2) := Int.mul_nonneg (by omega) (by omega)
  have hp5 : 0 ≤ d * (14 * k - 10 * d - 33) := Int.mul_nonneg hd0 (by omega)
  omega

private theorem pos_of_mul_pos {a b : Int} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
  by_cases hle : b ≤ 0
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ha) hle
    omega
  · omega

/-- **Lemma 7.4 (Subcase 2b, `m ≥ 3`):** across all three regimes (`3 ≤ k ≤ 8`, `k = 9`, `k ≥ 10`),
when `(threshR1 k : Int) ≤ Δ₀`, `lowerZ k Δ₀ 0 d b j > (d + b) * (2k - 2 - d - b)`. -/
theorem lemma7_4_subcase2b {k Δ₀ d b j : Int} (hk : 3 ≤ k)
    (hΔ : (threshR1 k.toNat : Int) ≤ Δ₀) (hd0 : 0 ≤ d) (hdk : d ≤ k - 1)
    (hb1 : 1 ≤ b) (_hb_hi : b ≤ 2 * k - 1 - d) (hj0 : 0 ≤ j) (_hj_hi : j ≤ 2 * k - 1 - d - b) :
    (d + b) * (2 * k - 2 - d - b) < lowerZ k Δ₀ 0 d b j := by
  have hk_nat : 3 ≤ k.toNat := by omega
  have h4 : 4 * k - 2 ≤ Δ₀ := by
    have h4n : 4 * k.toNat - 2 ≤ threshR1 k.toNat := four_mul_sub_two_le_threshR1 hk_nat
    omega
  have hbranch : (2 * j ≤ k - 2 → 0 < Q1AZ k Δ₀ d b j) ∧ (k - 2 ≤ 2 * j → 0 < Q1BZ k Δ₀ d b j) →
      (d + b) * (2 * k - 2 - d - b) < lowerZ k Δ₀ 0 d b j := by
    rintro ⟨hA, hB⟩
    unfold lowerZ betaStarZ
    by_cases hj : 2 * j ≤ k - 2
    · have hmax : max (betaIZ k Δ₀ d j) (betaIIZ k Δ₀ d) = betaIZ k Δ₀ d j := by
        unfold betaIZ betaIIZ; omega
      rw [hmax]; have hpos := hA hj; unfold Q1AZ at hpos; omega
    · have hjge : k - 2 ≤ 2 * j := by omega
      have hmax : max (betaIZ k Δ₀ d j) (betaIIZ k Δ₀ d) = betaIIZ k Δ₀ d := by
        unfold betaIZ betaIIZ; omega
      rw [hmax]; have hpos := hB hjge; unfold Q1BZ at hpos; omega
  apply hbranch
  by_cases hk8 : k ≤ 8
  · have hsD : 0 ≤ Δ₀ - (4 * k - 2) := by omega
    constructor
    · intro hj
      have hQ0 := regimeI_Q1A0_ge hk h4 hd0 hdk hb1
      have hQe := regimeI_twoQ1B_ge hk hk8 hsD hd0 hdk hb1 (Int.le_refl (k - 2))
      have hcon := sublemma7_4_0_concavity k Δ₀ d b j
      by_cases hj0' : j = 0
      · subst hj0'; omega
      · have hp1 : 2 * (k - 2 - 2 * j) * 2 ≤ 2 * (k - 2 - 2 * j) * Q1AZ k Δ₀ d b 0 :=
          Int.mul_le_mul_of_nonneg_left hQ0 (by omega)
        have hp2 : 1 * 8 ≤ (2 * j) * twoQ1BOfTwoJ k Δ₀ d b (k - 2) :=
          Int.mul_le_mul (by omega) hQe (by omega) (by omega)
        have hp3 : 0 ≤ 4 * (k - 2) * j * (k - 2 - 2 * j) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) hj0) (by omega)
        exact pos_of_mul_pos (by omega) (by grind : 0 < 2 * (k - 2) * Q1AZ k Δ₀ d b j)
    · intro hj
      have h2Q := regimeI_twoQ1B_ge hk hk8 hsD hd0 hdk hb1 hj
      rw [twoQ1BOfTwoJ_eq] at h2Q; omega
  · by_cases hk9 : k = 9
    · subst hk9
      constructor
      · intro hj
        have hQ0 := regimeI_Q1A0_ge (k := 9) (by omega) h4 hd0 (by omega) hb1
        have hQ3 := regimeII_Q1A3_ge h4 hd0 (by omega) hb1
        have hid3 : 3 * Q1AZ 9 Δ₀ d b j =
            (3 - j) * Q1AZ 9 Δ₀ d b 0 + j * Q1AZ 9 Δ₀ d b 3 + 12 * (j * (3 - j)) := by
          unfold Q1AZ betaIZ baseZ; grind
        have hp1 : (3 - j) * 2 ≤ (3 - j) * Q1AZ 9 Δ₀ d b 0 :=
          Int.mul_le_mul_of_nonneg_left hQ0 (by omega : 0 ≤ 3 - j)
        have hp2 : j * 10 ≤ j * Q1AZ 9 Δ₀ d b 3 := Int.mul_le_mul_of_nonneg_left hQ3 hj0
        have hp3 : 0 ≤ j * (3 - j) := Int.mul_nonneg hj0 (by omega)
        have hpos3 : 0 < 3 * Q1AZ 9 Δ₀ d b j := by grind
        omega
      · intro hj
        have h2Q := regimeII_twoQ1B_ge (twoJ := 2 * j) h4 hd0 (by omega) hb1 (by omega)
        rw [twoQ1BOfTwoJ_eq] at h2Q; omega
    · have hk10 : 10 ≤ k := by omega
      have h5 : 22 * k - 24 ≤ 5 * Δ₀ := by
        have h5n := five_mul_threshR1_ge (k := k.toNat) (by omega); omega
      constructor
      · intro hj
        have hQ0 := regimeIII_Q1A0_ge hk10 h5 hd0 hdk hb1
        have hQe := regimeIII_twoQ1B_ge (twoJ := k - 2) hk10 h5 hd0 hdk hb1 (Int.le_refl _)
        have hcon := sublemma7_4_0_concavity k Δ₀ d b j
        by_cases hj0' : j = 0
        · subst hj0'; omega
        · have hp1 : 2 * (k - 2 - 2 * j) * 2 ≤ 2 * (k - 2 - 2 * j) * Q1AZ k Δ₀ d b 0 :=
            Int.mul_le_mul_of_nonneg_left hQ0 (by omega)
          have hp2 : 1 * twoQ1BOfTwoJ k Δ₀ d b (k - 2) ≤ (2 * j) * twoQ1BOfTwoJ k Δ₀ d b (k - 2) :=
            Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ 2 * j) (by omega)
          have hp3 : 0 ≤ 4 * (k - 2) * j * (k - 2 - 2 * j) :=
            Int.mul_nonneg (Int.mul_nonneg (by omega) hj0) (by omega)
          exact pos_of_mul_pos (by omega) (by grind : 0 < 2 * (k - 2) * Q1AZ k Δ₀ d b j)
      · intro hj
        have h2Q := regimeIII_twoQ1B_ge (twoJ := 2 * j) hk10 h5 hd0 hdk hb1 hj
        rw [twoQ1BOfTwoJ_eq] at h2Q; omega

end

end KGLow
