import HassePairs
import HasseTableFlow
import HasseGridSize

/-! The Lagrange stage of a points stage. The evaluation leaves the interpolation
values at the retained grid points as integer pairs with a common denominator: a record
table whose record `i` holds the point `t i` and the numerator `a i` of `a i / c`, the
common denominator `c`, their number and their width. The Lagrange stage sums
`a i / c` times the Lagrange weight of `t i` at zero, as unreduced pairs at the width of
the table, and recovers the natural value by one exact division. The weight of `t i` is
`∏ j ≠ i, t j / (t j - t i)`, the same rational as the evaluator's `weight`, with the
product of the points for its numerator and the product of their differences for its
denominator. The sum is accumulated by the cross product. The bit bound `lagBits` on the
two components of the accumulated pair gives the width at which the division is exact. -/
namespace HasseCounting.Stack.Lagrange

open HasseCounting.Stack Odometer Arith Routines Records
open CoMoMRecursiveEvaluator CoMoMGenericMinors

variable {κ : Type} [Fintype κ] [DecidableEq κ] {r : ℕ}

/-! ### The unreduced Lagrange sum -/

/-- The points other than the `i`th. -/
def others (k i : ℕ) : Finset ℕ := Finset.range k \ {i}

theorem mem_others {k i j : ℕ} : j ∈ others k i ↔ j < k ∧ j ≠ i := by
  simp [others]

/-- The other points, one more. -/
theorem others_succ (k i : ℕ) :
    others (k+1) i = if k = i then others k i else insert k (others k i) := by
  unfold others
  by_cases h : k = i
  · subst h
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, eq_comm (a := j),
      ite_true]
    omega
  · ext j
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_range, Finset.mem_singleton, h,
      ite_false]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge j k with h3 | h3
      · exact Or.inr ⟨h3, h2⟩
      · exact Or.inl (by omega)
    · rintro (rfl | ⟨h1, h2⟩)
      · omega
      · exact ⟨by omega, h2⟩

/-- The product of the other points. -/
def lagNum (t : ℕ → ℕ) (k i : ℕ) : ℤ := ∏ j ∈ others k i, (t j : ℤ)

/-- The product of the differences of the other points to the `i`th. -/
def lagDen (t : ℕ → ℕ) (k i : ℕ) : ℤ := ∏ j ∈ others k i, ((t j : ℤ) - (t i : ℤ))

/-- The Lagrange sum at zero of the values `a i / c` at the points `t i`. -/
def lagrange (t : ℕ → ℕ) (a : ℕ → ℤ) (c : ℤ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range k, ((a i : ℚ)/c) * ((lagNum t k i : ℚ)/(lagDen t k i : ℚ))

theorem lagDen_ne_zero {t : ℕ → ℕ} {k i : ℕ} (hinj : ∀ i < k, ∀ j < k, t i = t j → i = j)
    (hi : i < k) : lagDen t k i ≠ 0 := by
  rw [lagDen, Finset.prod_ne_zero_iff]
  intro j hj
  have hj' := mem_others.mp hj
  refine sub_ne_zero.mpr fun e => hj'.2 (hinj j hj'.1 i hi (Int.natCast_inj.mp e))

/-- Erasing the image of a point erases the point first. -/
theorem erase_image_eq {α : Type} [DecidableEq α] {s : Finset ℕ} {f : ℕ → α} {i : ℕ} (hi : i ∈ s)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) :
    (s.image f).erase (f i) = (s.erase i).image f := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, y, hy, fyeq⟩
    exact ⟨y, ⟨fun e => hne (fyeq.symm.trans (congrArg f e)), hy⟩, fyeq⟩
  · rintro ⟨y, ⟨yne, hy⟩, fyeq⟩
    exact ⟨fun e => yne (hinj y hy i hi (fyeq.trans e)), y, hy, fyeq⟩

/-- The evaluator's weight is the quotient of the other point by its difference. -/
theorem weight_eq {ti tj : ℚ} (htj : tj ≠ 0) (hne : tj ≠ ti) :
    (HasseCounting.weight ti tj : ℚ) = tj / (tj - ti) := by
  unfold HasseCounting.weight
  have h1 : ti - tj ≠ 0 := sub_ne_zero.mpr (fun e => hne e.symm)
  have h2 : tj - ti ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  ring

/-- The unreduced Lagrange sum of the values at the retained points is the value the
evaluator recovers on the grid, when the points enumerate the grid. -/
theorem lagrange_recover {D B : κ → Alphabet r → ℚ} (N : ℕ) (p : Alphabet r → ℤ) {k : ℕ}
    {t : ℕ → ℕ} {a : ℕ → ℤ} {c : ℤ}
    (hinj : ∀ i < k, ∀ j < k, t i = t j → i = j)
    (hval : ∀ i < k, ((a i : ℚ)/c) = Exec.point r (perturb D B ((t i : ℚ))) (fun _ => 1) p)
    (hpos : ∀ i < k, (0 : ℚ) < (t i : ℚ))
    (himage : Exec.grid D B N = (Finset.range k).image (fun i => (t i : ℚ))) :
    lagrange t a c k = Exec.recover D B N p := by
  have hmem : ∀ j ∈ Finset.range k, j < k := fun j hj => Finset.mem_range.mp hj
  have hsub : ∀ x ∈ Finset.range k, ∀ y ∈ Finset.range k,
      ((t x : ℚ) : ℚ) = (t y : ℚ) → x = y := fun x hx y hy e =>
    hinj x (hmem x hx) y (hmem y hy) (by exact_mod_cast e)
  rw [lagrange, Exec.recover, Exec.interpolate, himage, Finset.sum_image hsub]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < k := hmem i hi
  have hother : ∀ x ∈ Finset.range k \ {i}, x ∈ Finset.range k := fun x hx =>
    Finset.mem_range.mpr (hmem x (Finset.mem_sdiff.mp hx).1)
  have hinj' : ∀ x ∈ Finset.range k \ {i}, ∀ y ∈ Finset.range k \ {i},
      ((t x : ℚ) : ℚ) = ((t y : ℚ) : ℚ) → x = y :=
    fun x hx y hy e => hinj x (hmem x (hother x hx)) y (hmem y (hother y hy)) (by exact_mod_cast e)
  rw [hval i hi', erase_image_eq hi hsub, Finset.erase_eq, Finset.prod_image hinj',
    show Finset.range k \ {i} = others k i from rfl]
  have e : ∀ j ∈ others k i, (HasseCounting.weight ((t i : ℚ)) ((t j : ℚ)) : ℚ) =
      ((t j : ℚ)) / ((t j : ℚ) - (t i : ℚ)) := by
    intro j hj
    have hj' := mem_others.mp hj
    exact weight_eq (ne_of_gt (hpos j hj'.1))
      (fun e => hj'.2 (hinj j hj'.1 i hi' (by exact_mod_cast e)))
  unfold lagNum lagDen
  push_cast
  rw [← Finset.prod_div_distrib]
  congr 1
  exact Finset.prod_congr rfl (fun j hj => (e j hj).symm)

/-! ### The accumulated pair -/

/-- The denominator of the pair accumulated over the first `m` passes: the running
denominator times the denominator `c * lagDen m` of the next term. -/
def lagAccD (t : ℕ → ℕ) (a : ℕ → ℤ) (c : ℤ) (k : ℕ) : ℕ → ℤ
  | 0 => 1
  | m+1 => lagAccD t a c k m * (c * lagDen t k m)

/-- The numerator of the pair accumulated over the first `m` passes: the cross product
of the running pair with the next term `(a m * lagNum m) / (c * lagDen m)`. -/
def lagAccN (t : ℕ → ℕ) (a : ℕ → ℤ) (c : ℤ) (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | m+1 => lagAccN t a c k m * (c * lagDen t k m) + (a m * lagNum t k m) * lagAccD t a c k m

/-- The accumulated pair represents the partial Lagrange sum and its denominator is
nonzero. -/
theorem lagAcc_value (t : ℕ → ℕ) (a : ℕ → ℤ) {c : ℤ} (hc : c ≠ 0) (k : ℕ)
    (hd : ∀ i < k, lagDen t k i ≠ 0) (m : ℕ) (hm : m ≤ k) :
    ((lagAccN t a c k m : ℚ) / (lagAccD t a c k m : ℚ)) =
      ∑ i ∈ Finset.range m, ((a i : ℚ)/c) * ((lagNum t k i : ℚ)/(lagDen t k i : ℚ)) ∧
    lagAccD t a c k m ≠ 0 := by
  induction m with
  | zero => simp [lagAccN, lagAccD]
  | succ m ih =>
    obtain ⟨e1, e2⟩ := ih (by omega)
    have hd' : lagDen t k m ≠ 0 := hd m (by omega)
    have e3 : (c * lagDen t k m : ℤ) ≠ 0 := mul_ne_zero hc hd'
    have hB : (((a m : ℚ)/c) * ((lagNum t k m : ℚ)/(lagDen t k m : ℚ))) =
        ((a m * lagNum t k m : ℤ) : ℚ) / ((c * lagDen t k m : ℤ) : ℚ) := by
      push_cast
      exact div_mul_div_comm _ _ _ _
    have hD0 : ((lagAccD t a c k m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast e2
    have hC0 : ((c * lagDen t k m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast e3
    have value : ((lagAccN t a c k (m+1) : ℚ) / (lagAccD t a c k (m+1) : ℚ)) =
        ((lagAccN t a c k m : ℚ) / (lagAccD t a c k m : ℚ)) +
        (((a m : ℚ)/c) * ((lagNum t k m : ℚ)/(lagDen t k m : ℚ))) := by
      simp only [lagAccN, lagAccD]
      rw [hB, div_add_div _ _ hD0 hC0]
      push_cast
      ring
    exact ⟨by rw [Finset.sum_range_succ, value, e1], by exact_mod_cast mul_ne_zero e2 e3⟩

/-! ### The magnitudes -/

theorem card_others_le (k i : ℕ) : (others k i).card ≤ k := by
  unfold others
  rw [Finset.card_sdiff]
  simp only [Finset.card_range]
  omega

theorem abs_sub_le_abs_add (x y : ℤ) : |x - y| ≤ |x| + |y| := by
  rw [abs_sub_comm, sub_eq_add_neg]
  exact (abs_add_le y (-x)).trans_eq (by rw [abs_neg, add_comm])

theorem cast_pow_nat (a b : ℕ) : ((a ^ b : ℕ) : ℤ) = (a : ℤ) ^ b := Nat.cast_pow a b

/-- The product of the other points is below the `k`th power of a bound on the points. -/
theorem abs_lagNum_le {t : ℕ → ℕ} {k i G : ℕ} (hG : ∀ j < k, (t j : ℤ) ≤ G) (hG1 : 1 ≤ G) :
    |lagNum t k i| ≤ ((G ^ k : ℕ) : ℤ) := by
  have hle : ∀ j ∈ others k i, |(t j : ℤ)| ≤ (G : ℤ) := by
    intro j hj
    exact (abs_of_nonneg (Int.natCast_nonneg (t j)) : |(t j : ℤ)| = (t j : ℤ)).le.trans
      (hG j (mem_others.mp hj).1)
  calc |lagNum t k i| = ∏ j ∈ others k i, |(t j : ℤ)| := Finset.abs_prod _ _
    _ ≤ ∏ _j ∈ others k i, (G : ℤ) := Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) hle
    _ = ((G ^ (others k i).card : ℕ) : ℤ) := by rw [Finset.prod_const]; exact cast_pow_nat _ _
    _ ≤ ((G ^ k : ℕ) : ℤ) := Nat.cast_le.mpr (Nat.pow_le_pow_right hG1 (card_others_le k i))

/-- The product of the differences is below the `k`th power of twice a bound on the
points. -/
theorem abs_lagDen_le {t : ℕ → ℕ} {k i G : ℕ} (hi : i < k) (hG : ∀ j < k, (t j : ℤ) ≤ G)
    (hG1 : 1 ≤ G) :
    |lagDen t k i| ≤ (((2 * G) ^ k : ℕ) : ℤ) := by
  have hle : ∀ j ∈ others k i, |((t j : ℤ) - (t i : ℤ))| ≤ ((2 * G : ℕ) : ℤ) := by
    intro j hj
    have hj' := mem_others.mp hj
    refine le_trans (abs_sub_le_abs_add _ _) ?_
    have h1 : |(t j : ℤ)| = (t j : ℤ) := abs_of_nonneg (Int.natCast_nonneg _)
    have h2 : |(t i : ℤ)| = (t i : ℤ) := abs_of_nonneg (Int.natCast_nonneg _)
    have h4 : ((2 * G : ℕ) : ℤ) = (G : ℤ) + (G : ℤ) := by push_cast; ring
    rw [h1, h2, h4]
    have h5 := hG j hj'.1
    have h6 := hG i hi
    linarith
  calc |lagDen t k i| = ∏ j ∈ others k i, |((t j : ℤ) - (t i : ℤ))| := Finset.abs_prod _ _
    _ ≤ ∏ _j ∈ others k i, ((2 * G : ℕ) : ℤ) := Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) hle
    _ = ((((2 * G) ^ (others k i).card : ℕ) : ℕ) : ℤ) := by
      rw [Finset.prod_const]
      exact cast_pow_nat _ _
    _ ≤ (((2 * G) ^ k : ℕ) : ℤ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega : 0 < 2 * G) (card_others_le k i))

/-- The accumulator after `m` passes: the numerator is below the `m`th power of twice
the factor `P = A (2G)^k` and the denominator below the `m`th power of `P` itself. -/
theorem abs_lagAcc_le (t : ℕ → ℕ) (a : ℕ → ℤ) {c : ℤ} {k A G : ℕ} (hA : ∀ i < k, |a i| ≤ A)
    (hc : |c| ≤ A) (hG : ∀ j < k, (t j : ℤ) ≤ G) (hG1 : 1 ≤ G) (m : ℕ) (hm : m ≤ k) :
    |lagAccN t a c k m| ≤ ((2 * (A * (2 * G) ^ k) : ℕ) : ℤ) ^ m ∧
      |lagAccD t a c k m| ≤ ((A * (2 * G) ^ k : ℕ) : ℤ) ^ m := by
  induction m with
  | zero => simp [lagAccN, lagAccD]
  | succ m ih =>
    obtain ⟨e1, e2⟩ := ih (by omega)
    have hP : (0 : ℤ) ≤ ((A * (2 * G) ^ k : ℕ) : ℤ) := by positivity
    have hA0 : (0 : ℤ) ≤ (A : ℤ) := by exact_mod_cast Nat.zero_le A
    have hN : |lagNum t k m| ≤ ((G ^ k : ℕ) : ℤ) := abs_lagNum_le hG hG1
    have hD : |lagDen t k m| ≤ (((2 * G) ^ k : ℕ) : ℤ) := abs_lagDen_le (by omega) hG hG1
    have hGD : ((G ^ k : ℕ) : ℤ) ≤ (((2 * G) ^ k : ℕ) : ℤ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_left (by omega) k)
    have hP1 : |c * lagDen t k m| ≤ ((A * (2 * G) ^ k : ℕ) : ℤ) := by
      rw [abs_mul]
      refine le_trans (mul_le_mul hc hD (abs_nonneg _) hA0) ?_
      exact le_rfl
    have hP2 : |a m * lagNum t k m| ≤ ((A * (2 * G) ^ k : ℕ) : ℤ) := by
      rw [abs_mul]
      refine le_trans (mul_le_mul (hA m (by omega)) (le_trans hN hGD) (abs_nonneg _) hA0) ?_
      exact le_rfl
    have hPm : ((A * (2 * G) ^ k : ℕ) : ℤ) ^ m ≤ ((2 * (A * (2 * G) ^ k) : ℕ) : ℤ) ^ m :=
      pow_le_pow_left₀ hP (by
        exact_mod_cast Nat.le_mul_of_pos_left _ (by omega : (0:ℕ) < 2)) m
    have h2P0 : (0 : ℤ) ≤ ((2 * (A * (2 * G) ^ k) : ℕ) : ℤ) := by positivity
    constructor
    · rw [lagAccN]
      refine le_trans (abs_add_le _ _) ?_
      simp only [abs_mul, pow_succ]
      have h9 : |lagAccN t a c k m| * (|c| * |lagDen t k m|) ≤
          ((2 * (A * (2 * G) ^ k) : ℕ) : ℤ) ^ m * ((A * (2 * G) ^ k : ℕ) : ℤ) := by
        have h9' : |lagAccN t a c k m| * |c * lagDen t k m| ≤
            ((2 * (A * (2 * G) ^ k) : ℕ) : ℤ) ^ m * ((A * (2 * G) ^ k : ℕ) : ℤ) :=
          mul_le_mul e1 hP1 (abs_nonneg _) (pow_nonneg h2P0 m)
        rwa [abs_mul] at h9'
      have h10 : |a m| * |lagNum t k m| * |lagAccD t a c k m| ≤
          ((A * (2 * G) ^ k : ℕ) : ℤ) * ((A * (2 * G) ^ k : ℕ) : ℤ) ^ m := by
        have h10' : |a m * lagNum t k m| * |lagAccD t a c k m| ≤
            ((A * (2 * G) ^ k : ℕ) : ℤ) * ((A * (2 * G) ^ k : ℕ) : ℤ) ^ m :=
          mul_le_mul hP2 e2 (abs_nonneg _) hP
        rwa [abs_mul] at h10'
      have h11 : ((A * (2 * G) ^ k : ℕ) : ℤ) * ((A * (2 * G) ^ k : ℕ) : ℤ) ^ m ≤
          ((A * (2 * G) ^ k : ℕ) : ℤ) * ((2 * (A * (2 * G) ^ k) : ℕ) : ℤ) ^ m :=
        mul_le_mul_of_nonneg_left hPm hP
      have h12 : ((2 * (A * (2 * G) ^ k) : ℕ) : ℤ) = 2 * ((A * (2 * G) ^ k : ℕ) : ℤ) := by
        push_cast
        ring
      have h13 : ((2 * (A * (2 * G) ^ k) : ℕ) : ℤ) ^ m * ((2 * (A * (2 * G) ^ k) : ℕ) : ℤ) =
          2 * (((2 * (A * (2 * G) ^ k) : ℕ) : ℤ) ^ m * ((A * (2 * G) ^ k : ℕ) : ℤ)) := by
        rw [h12]
        ring
      nlinarith [h13]
    · rw [lagAccD, abs_mul]
      calc |lagAccD t a c k m| * |c * lagDen t k m| ≤
            |lagAccD t a c k m| * ((A * (2 * G) ^ k : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left hP1 (abs_nonneg _)
        _ = ((A * (2 * G) ^ k : ℕ) : ℤ) * |lagAccD t a c k m| := mul_comm _ _
        _ ≤ ((A * (2 * G) ^ k : ℕ) : ℤ) * ((A * (2 * G) ^ k : ℕ) : ℤ) ^ m :=
            mul_le_mul_of_nonneg_left e2 hP
        _ = ((A * (2 * G) ^ k : ℕ) : ℤ) ^ (m+1) := by
          rw [mul_comm]
          exact (pow_succ _ m).symm

/-- The bit bound of the accumulated pair: the exponent of the power of two that bounds
both of its components, for values and a common denominator below `2^β` and points
below `2^g`. -/
def lagBits (k g β : ℕ) : ℕ := k * (1+β) + (g+1) * k * k

theorem lagAcc_le_two_pow (t : ℕ → ℕ) (a : ℕ → ℤ) {c : ℤ} {k A G β g : ℕ}
    (hA : ∀ i < k, |a i| ≤ A) (hc : |c| ≤ A) (hG : ∀ j < k, (t j : ℤ) ≤ G) (hG1 : 1 ≤ G)
    (hβ : A ≤ 2 ^ β) (hg : G < 2 ^ g) :
    |lagAccN t a c k k| ≤ ((2 ^ lagBits k g β : ℕ) : ℤ) ∧
      |lagAccD t a c k k| ≤ ((2 ^ lagBits k g β : ℕ) : ℤ) := by
  have h1 := abs_lagAcc_le t a hA hc hG hG1 k le_rfl
  have h2G : (2 * G) ^ k ≤ 2 ^ ((g+1) * k) := by
    calc (2 * G) ^ k ≤ (2 ^ (g+1)) ^ k := Nat.pow_le_pow_left (by omega) k
      _ = 2 ^ ((g+1) * k) := (pow_mul 2 (g+1) k).symm
  have hP : A * (2 * G) ^ k ≤ 2 ^ (β + (g+1) * k) := calc
      A * (2 * G) ^ k ≤ 2 ^ β * 2 ^ ((g+1) * k) := Nat.mul_le_mul hβ h2G
      _ = 2 ^ (β + (g+1) * k) := (pow_add 2 β ((g+1) * k)).symm
  have h2P : 2 * (A * (2 * G) ^ k) ≤ 2 ^ ((1+β) + (g+1) * k) := calc
      2 * (A * (2 * G) ^ k) ≤ 2 * 2 ^ (β + (g+1) * k) := by omega
      _ = 2 ^ (1 + (β + (g+1) * k)) := by rw [pow_add]; ring
      _ = 2 ^ ((1+β) + (g+1) * k) := by congr 1; ring
  have e3 : ((1+β) + (g+1) * k) * k = lagBits k g β := by unfold lagBits; ring
  have e4 : (β + (g+1) * k) * k ≤ lagBits k g β := by
    unfold lagBits
    rw [add_mul, add_mul, mul_comm β k]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.le_add_left β 1)) _
  have h3 : (2 * (A * (2 * G) ^ k)) ^ k ≤ 2 ^ (lagBits k g β) := by
    calc (2 * (A * (2 * G) ^ k)) ^ k ≤ (2 ^ ((1+β) + (g+1) * k)) ^ k :=
          Nat.pow_le_pow_left h2P k
      _ = 2 ^ (((1+β) + (g+1) * k) * k) := (pow_mul 2 ((1+β) + (g+1) * k) k).symm
      _ = 2 ^ (lagBits k g β) := by rw [e3]
  have h4 : (A * (2 * G) ^ k) ^ k ≤ 2 ^ (lagBits k g β) := calc
      (A * (2 * G) ^ k) ^ k ≤ (2 ^ (β + (g+1) * k)) ^ k := Nat.pow_le_pow_left hP k
      _ = 2 ^ ((β + (g+1) * k) * k) := (pow_mul 2 (β + (g+1) * k) k).symm
      _ ≤ 2 ^ (lagBits k g β) := Nat.pow_le_pow_right (by decide) e4
  exact ⟨le_trans h1.1 (Nat.cast_le.mpr h3), le_trans h1.2 (Nat.cast_le.mpr h4)⟩


open HasseCounting.Stack Odometer Arith Routines Records Grid Layout

/-! ### Narrowing a word -/

/-- The low digits of the low digits. -/
theorem bits_take (w m n : ℕ) : (bits (w+m) n).take w = bits w n := by
  induction w generalizing n with
  | zero => simp [bits]
  | succ w ih =>
    rw [Nat.add_right_comm w 1 m, bits, bits, List.take_succ_cons, ih]

/-- A nonnegative value below `2^w` has the same low `w` digits at every width from
`w` on. -/
theorem enc_take {w Wp : ℕ} (hw : w ≤ Wp) {v : ℤ} (hv0 : 0 ≤ v) (hvw : v < 2^w) :
    (enc Wp v).take w = enc w v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hw
  have hpow : ((2^w : ℕ) : ℤ) ≤ ((2^(w+m) : ℕ) : ℤ) :=
    Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : v % 2^(w+m) = v := Int.emod_eq_of_lt hv0 (lt_of_lt_of_le hvw hpow)
  have h2 : v % 2^w = v := Int.emod_eq_of_lt hv0 (by exact_mod_cast hvw)
  rw [enc, enc, bits_take, h1, h2]

/-! ### The products of an inner pass -/

/-- The product of the points before `j`, other than the `i`th. -/
def innerN (t : ℕ → ℕ) (i j : ℕ) : ℤ := ∏ j' ∈ Finset.range j \ {i}, (t j' : ℤ)

/-- The product of their differences to the `i`th point. -/
def innerD (t : ℕ → ℕ) (i j : ℕ) : ℤ := ∏ j' ∈ Finset.range j \ {i}, ((t j' : ℤ) - (t i : ℤ))

theorem others_range (j i : ℕ) : Finset.range j \ {i} = others j i := rfl

theorem innerN_zero (t : ℕ → ℕ) (i : ℕ) : innerN t i 0 = 1 := Finset.prod_empty

theorem innerD_zero (t : ℕ → ℕ) (i : ℕ) : innerD t i 0 = 1 := Finset.prod_empty

/-- Another point multiplies the product of the points. -/
theorem innerN_succ {t : ℕ → ℕ} {i j : ℕ} (h : i ≠ j) :
    innerN t i (j+1) = innerN t i j * (t j : ℤ) := by
  rw [innerN, others_range, others_succ, ite_eq_right (Ne.symm h), Finset.prod_insert (by simp [others])]
  exact mul_comm _ _

/-- Another point's difference multiplies the product of the differences. -/
theorem innerD_succ {t : ℕ → ℕ} {i j : ℕ} (h : i ≠ j) :
    innerD t i (j+1) = innerD t i j * ((t j : ℤ) - (t i : ℤ)) := by
  rw [innerD, others_range, others_succ, ite_eq_right (Ne.symm h), Finset.prod_insert (by simp [others])]
  exact mul_comm _ _

/-- The outer pass's own point changes nothing. -/
theorem innerN_self {t : ℕ → ℕ} {i j : ℕ} (h : i = j) : innerN t i (j+1) = innerN t i j := by
  rw [innerN, others_range, others_succ, ite_eq_left h.symm]
  rfl

theorem innerD_self {t : ℕ → ℕ} {i j : ℕ} (h : i = j) : innerD t i (j+1) = innerD t i j := by
  rw [innerD, others_range, others_succ, ite_eq_left h.symm]
  rfl

/-- After every pass the products are the numerator and the denominator of the weight. -/
theorem innerN_end (t : ℕ → ℕ) (i k : ℕ) : innerN t i k = lagNum t k i := rfl

theorem innerD_end (t : ℕ → ℕ) (i k : ℕ) : innerD t i k = lagDen t k i := rfl

theorem innerN_step {t : ℕ → ℕ} {i j : ℕ} :
    (if i = j then innerN t i j else innerN t i j * (t j : ℤ)) = innerN t i (j+1) := by
  by_cases h : i = j
  · simp only [ite_eq_left h, innerN_self h]
  · rw [ite_eq_right h, innerN_succ h]

theorem innerD_step {t : ℕ → ℕ} {i j : ℕ} :
    (if i = j then innerD t i j else innerD t i j * ((t j : ℤ) - (t i : ℤ))) =
      innerD t i (j+1) := by
  by_cases h : i = j
  · simp only [ite_eq_left h, innerD_self h]
  · rw [ite_eq_right h, innerD_succ h]

/-! ### The record table -/

/-- The record table of the pairs: record `i` holds the point `t i` and the numerator
`a i`, the point on top when the record is read. -/
def lagRecords (Wp : ℕ) (t : ℕ → ℕ) (a : ℕ → ℤ) (k : ℕ) : List (List Bool) :=
  (List.range k).map fun i => enc Wp ((t i : ℤ)) ++ enc Wp (a i)

theorem lagRecords_card (Wp : ℕ) (t : ℕ → ℕ) (a : ℕ → ℤ) (k : ℕ) :
    (lagRecords Wp t a k).length = k := by simp [lagRecords]

theorem lagRecords_length (Wp : ℕ) (t : ℕ → ℕ) (a : ℕ → ℤ) (k i : ℕ) (hi : i < k) :
    (lagRecords Wp t a k)[i]'(by rw [lagRecords_card]; exact hi) =
      enc Wp ((t i : ℤ)) ++ enc Wp (a i) := by
  simp only [lagRecords, List.getElem_map, List.getElem_range]

theorem lagRecords_width (Wp : ℕ) (t : ℕ → ℕ) (a : ℕ → ℤ) (k : ℕ) :
    ∀ r ∈ lagRecords Wp t a k, r.length = 2 * Wp := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  rw [List.length_append, enc_length, enc_length]
  ring

theorem lagRecords_flat (Wp : ℕ) (t : ℕ → ℕ) (a : ℕ → ℤ) (k : ℕ) :
    ((lagRecords Wp t a k).map (fun r => r.length)).sum = 2 * Wp * k := by
  induction k with
  | zero => simp [lagRecords]
  | succ k ih =>
    have e : lagRecords Wp t a (k+1) =
        lagRecords Wp t a k ++ [enc Wp ((t k : ℤ)) ++ enc Wp (a k)] := by
      simp [lagRecords, List.range_succ]
    classical
    rw [e, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_append,
      enc_length]
    ring

theorem readCost_mono {i k W : ℕ} (h : i ≤ k) : Records.readCost i W ≤ Records.readCost k W := by
  unfold Records.readCost
  have h1 : i*(2*W+3) ≤ k*(2*W+3) := Nat.mul_le_mul_right _ h
  have h2 : (i+1)*W ≤ (k+1)*W := Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### The stacks of the stage -/

section Stacks

set_option linter.unusedSectionVars false

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- The stacks of the Lagrange stage: the seven stacks of the arithmetic unit, the
seven of the record table, the count of the pairs with the loop registers of the outer
and the inner loop and the copy of the count, the common denominator, the width of the
pairs with its predecessor, the point and the numerator of the outer pass, the point of
the inner pass with a copy of the outer point and a copy of the common denominator, the
weight pair, the factor and then term pair, the output pair of the pair operations, the
accumulator pair, the saved word of a pair addition, the three stacks of the
comparison, the quotient, the narrowed quotient and two scratch stacks. -/
inductive Reg
  | lhs | rhs | aout | factor | saved | result | quo
  | tab | idx | wid | tcnt | buf | tmp | io
  | cnt | c2 | kn | kc
  | den | pw | qw
  | pt | bn | pj | pc | cd
  | wn | wd | tn | td | on | od | an | ad
  | xx | cx | cxd | ne | q | vo | t1 | t2
  deriving DecidableEq

namespace Reg

/-- The stacks of the unit. -/
def unit : List Reg := [.lhs, .rhs, .aout, .factor, .saved, .result, .quo]

/-- The stacks of the record table. -/
def table : List Reg := [.tab, .idx, .wid, .tcnt, .buf, .tmp, .io]

/-- The registers whose stacks the evaluation stage fills. -/
def input : List Reg := [.cnt, .tab, .den, .pw]

/-- Every stack. -/
def all : List Reg :=
  unit ++ table ++ [.cnt, .c2, .kn, .kc, .den, .pw, .qw, .pt, .bn, .pj, .pc, .cd, .wn, .wd, .tn,
    .td, .on, .od, .an, .ad, .xx, .cx, .cxd, .ne, .q, .vo, .t1, .t2]

theorem unit_nodup : unit.Nodup := by decide

theorem table_nodup : table.Nodup := by decide

theorem all_nodup : all.Nodup := by decide

theorem mem_all (x : Reg) : x ∈ all := by cases x <;> simp [all, unit, table]

/-- The unit is disjoint from the input registers. -/
theorem not_mem_input_of_mem_unit {x : Reg} (hx : x ∈ unit) : x ∉ input := by
  intro h
  have hx' : x ∈ [Reg.lhs, Reg.rhs, Reg.aout, Reg.factor, Reg.saved, Reg.result, Reg.quo] := hx
  have h' : x ∈ [Reg.cnt, Reg.tab, Reg.den, Reg.pw] := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx' h'
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h'

/-- The table's scratch registers are disjoint from the input registers. -/
theorem not_mem_input_tcnt : (Reg.tcnt : Reg) ∉ input := by decide
theorem not_mem_input_buf : (Reg.buf : Reg) ∉ input := by decide
theorem not_mem_input_tmp : (Reg.tmp : Reg) ∉ input := by decide

/-- The unit is disjoint from the registers of the inner loop. -/
theorem unit_disj_k : ∀ x ∈ unit, x ∉ [Reg.kn, Reg.kc, Reg.wn, Reg.wd] := by
  intro x hx
  simp only [unit, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The unit is disjoint from the registers of the accumulator and the outer loop. -/
theorem unit_disj_c : ∀ x ∈ unit, x ∉ [Reg.cnt, Reg.c2, Reg.an, Reg.ad] := by
  intro x hx
  simp only [unit, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The table's scratch registers are disjoint from those of the inner loop. -/
theorem tcnt_disj_k : ∀ x ∈ [Reg.tcnt, Reg.buf, Reg.tmp], x ∉ [Reg.kn, Reg.kc, Reg.wn, Reg.wd] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide

/-- The table's scratch registers are disjoint from those of the accumulator and the
outer loop. -/
theorem tcnt_disj_c : ∀ x ∈ [Reg.tcnt, Reg.buf, Reg.tmp], x ∉ [Reg.cnt, Reg.c2, Reg.an, Reg.ad] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide

end Reg

/-- The stacks of the Lagrange stage, one per register. -/
abbrev Lag (K : Type) := Reg → K

namespace Lag

variable (l : Lag K)

/-- The arithmetic unit. -/
def u : Arith.Wiring K := ⟨(l .lhs), (l .rhs), (l .aout), (l .factor), (l .saved), (l .result), (l .quo)⟩

/-- The record table of the pairs. -/
def tb : Arith.Table K := ⟨(l .tab), (l .idx), (l .wid), (l .tcnt), (l .buf), (l .tmp), (l .io)⟩

/-- Every stack of the stage, in the order of the registers. -/
def stackList : List K := Reg.all.map l

/-- The accumulator pair. -/
def acc : Arith.Pair K := ⟨(l .an), (l .ad)⟩
/-- The weight pair. -/
def wt : Arith.Pair K := ⟨(l .wn), (l .wd)⟩
/-- The pair a pair operation outputs to. -/
def out : Arith.Pair K := ⟨(l .on), (l .od)⟩
/-- The factor pair of an inner pass, the term pair of an outer pass. -/
def factor : Arith.Pair K := ⟨(l .tn), (l .td)⟩
/-- The pair of the outer numerator and the common denominator. -/
def left : Arith.Pair K := ⟨(l .bn), (l .cd)⟩

variable {l : Lag K}

theorem list_u : l.u.list = Reg.unit.map l := rfl

theorem list_tb : l.tb.list = Reg.table.map l := rfl

theorem stacks_nodup (h : Function.Injective l) : l.stackList.Nodup :=
  (List.nodup_map_iff (l := Reg.all) h).mpr Reg.all_nodup

theorem u_nodup (h : Function.Injective l) : l.u.list.Nodup :=
  (List.nodup_map_iff (l := Reg.unit) h).mpr Reg.unit_nodup

theorem tb_nodup (h : Function.Injective l) : l.tb.list.Nodup :=
  (List.nodup_map_iff (l := Reg.table) h).mpr Reg.table_nodup

theorem mem_stacks (x : Reg) : l x ∈ l.stackList :=
  List.mem_map.mpr ⟨x, Reg.mem_all x, rfl⟩

/-- Distinct registers are distinct stacks. -/
theorem ne (h : Function.Injective l) {x y : Reg} (hne : x ≠ y) : l x ≠ l y := h.ne hne

/-- Distinct registers are distinct stacks, the registers given explicitly. -/
theorem ne' (h : Function.Injective l) (x y : Reg) (hne : x ≠ y) : l x ≠ l y := h.ne hne

/-- A stack outside an update keeps its content. -/
theorem update_of_ne (h : Function.Injective l) {x y : Reg} (hne : x ≠ y) {s : Store K}
    {v : List Bool} : (s[l x ↦ v]) (l y) = s (l y) := Function.update_of_ne (h.ne hne.symm) v s

/-- Distinct registers are distinct stacks, with the registers universally quantified. -/
theorem ne_all (h : Function.Injective l) : ∀ (x y : Reg), x ≠ y → (l x) ≠ (l y) :=
  fun _ _ hne => h.ne hne

/-- A stack outside an update keeps its content, with the registers universally quantified. -/
theorem update_ne' (h : Function.Injective l) : ∀ (x y : Reg), x ≠ y → ∀ {s : Store K}
    {v : List Bool}, (s[l x ↦ v]) (l y) = s (l y) := fun _ _ hne => Lag.update_of_ne h hne

theorem mem_unit (h : Function.Injective l) {x : Reg} : l x ∈ l.u.list ↔ x ∈ Reg.unit := by
  rw [list_u, List.mem_map]
  exact ⟨fun ⟨a, ha, e⟩ => h e ▸ ha, fun ha => ⟨x, ha, rfl⟩⟩

theorem mem_table (h : Function.Injective l) {x : Reg} : l x ∈ l.tb.list ↔ x ∈ Reg.table := by
  rw [list_tb, List.mem_map]
  exact ⟨fun ⟨a, ha, e⟩ => h e ▸ ha, fun ha => ⟨x, ha, rfl⟩⟩

/-- The unit stays clear on a change of a stack outside it. -/
theorem Clear.upd (hl : Function.Injective l) {s : Store K} (h : l.u.Clear s) {x : Reg}
    (hx : x ∉ Reg.unit) {v : List Bool} : l.u.Clear (s[l x ↦ v]) := by
  intro A hA
  rw [list_u] at hA
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hA
  have hxy : y ≠ x := fun e => hx (e ▸ hy)
  rw [Lag.update_of_ne hl hxy.symm]
  exact h _ ((mem_unit hl).mpr hy)

@[simp] theorem wt_num (l : Lag K) : l.wt.num = (l .wn) := rfl
@[simp] theorem wt_den (l : Lag K) : l.wt.den = (l .wd) := rfl
@[simp] theorem out_num (l : Lag K) : l.out.num = (l .on) := rfl
@[simp] theorem out_den (l : Lag K) : l.out.den = (l .od) := rfl
@[simp] theorem factor_num (l : Lag K) : l.factor.num = (l .tn) := rfl
@[simp] theorem factor_den (l : Lag K) : l.factor.den = (l .td) := rfl
@[simp] theorem acc_num (l : Lag K) : l.acc.num = (l .an) := rfl
@[simp] theorem acc_den (l : Lag K) : l.acc.den = (l .ad) := rfl
@[simp] theorem left_num (l : Lag K) : l.left.num = (l .bn) := rfl
@[simp] theorem left_den (l : Lag K) : l.left.den = (l .cd) := rfl
@[simp] theorem tb_tab (l : Lag K) : l.tb.tab = (l .tab) := rfl
@[simp] theorem tb_idx (l : Lag K) : l.tb.idx = (l .idx) := rfl
@[simp] theorem tb_wid (l : Lag K) : l.tb.wid = (l .wid) := rfl
@[simp] theorem tb_cnt (l : Lag K) : l.tb.cnt = (l .tcnt) := rfl
@[simp] theorem tb_buf (l : Lag K) : l.tb.buf = (l .buf) := rfl
@[simp] theorem tb_tmp (l : Lag K) : l.tb.tmp = (l .tmp) := rfl
@[simp] theorem tb_io (l : Lag K) : l.tb.io = (l .io) := rfl
@[simp] theorem u_lhs (l : Lag K) : l.u.lhs = (l .lhs) := rfl
@[simp] theorem u_rhs (l : Lag K) : l.u.rhs = (l .rhs) := rfl
@[simp] theorem u_out (l : Lag K) : l.u.out = (l .aout) := rfl

/-- The unit stays clear on a store agreeing with it on the unit's stacks. -/
theorem Clear.ext {s s' : Store K} (h : l.u.Clear s) (e : ∀ x : Reg, x ∈ Reg.unit → s (l x) = s' (l x)) :
    l.u.Clear s' := by
  intro A hA
  rw [Lag.list_u] at hA
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
  rw [← e x hx]
  exact h _ (by rw [Lag.list_u]; exact List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- The record table's three scratch stacks are empty. -/
def TClear (l : Lag K) (s : Store K) : Prop :=
  s (l .tcnt) = [] ∧ s (l .buf) = [] ∧ s (l .tmp) = []

/-- The table's scratch registers stay clear on a change of a stack outside them. -/
theorem TClear.upd (hl : Function.Injective l) {s : Store K} (h : l.TClear s) {x : Reg}
    (hx : x ∉ [Reg.tcnt, .buf, .tmp]) {v : List Bool} : l.TClear (s[l x ↦ v]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [Lag.update_of_ne hl (fun e => hx (by simp [e]))]
    exact h1
  · rw [Lag.update_of_ne hl (fun e => hx (by simp [e]))]
    exact h2
  · rw [Lag.update_of_ne hl (fun e => hx (by simp [e]))]
    exact h3

/-- The table's scratch registers stay clear on a store agreeing on them. -/
theorem TClear.ext {s s' : Store K} (h : l.TClear s)
    (e : ∀ x ∈ [Reg.tcnt, .buf, .tmp], s (l x) = s' (l x)) : l.TClear s' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← e _ (by decide)]
    exact h1
  · rw [← e _ (by decide)]
    exact h2
  · rw [← e _ (by decide)]
    exact h3

end Lag

open Lean Elab Tactic Meta in
/-- Prove that a concrete list of the stage's stacks is duplicate-free. The list is rewritten
to its registers, and every pair of registers is shown distinct: by decision when both are
concrete, else by a distinctness hypothesis in the context, through the injectivity of the
stacks. -/
elab "lag_nodup" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t ← whnf t
  let .app _ L := t | throwError "expected a `Nodup` goal"
  let mut elems : Array Expr := #[]
  let mut rest ← whnf L
  while rest.getAppFn.isConstOf ``List.cons do
    let args := rest.getAppArgs
    if args.size != 3 then throwError "ill-formed list"
    elems := elems.push (← whnf args[1]!)
    rest ← whnf args[2]!
  unless rest.getAppFn.isConstOf ``List.nil do
    throwError "expected a concrete list, got {rest}"
  unless elems.size ≥ 1 do throwError "empty list"
  let lExpr := elems[0]!.getAppFn
  for e in elems do
    unless e.getAppFn == lExpr && e.getAppArgs.size == 1 do
      throwError "not a stack of the stage: {e}"
  let mut hlOpt : Option FVarId := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOf ``Function.Injective && ty.getAppArgs.back? == some lExpr then
      hlOpt := some d.fvarId
  let some hlid := hlOpt | throwError "no injectivity hypothesis for {lExpr}"
  let hlName := (← hlid.getDecl).userName
  let pr ← `(tactic| (
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or, or_false,
        and_true, not_false_eq_true, Lag.list_u, Lag.list_tb, Reg.unit, Reg.table, List.map_cons,
        List.map_nil, Lag.tb_tab,
        Lag.tb_idx, Lag.tb_wid, Lag.tb_cnt, Lag.tb_buf, Lag.tb_tmp, Lag.tb_io, Lag.wt_num, Lag.wt_den,
        Lag.out_num, Lag.out_den, Lag.factor_num, Lag.factor_den, Lag.acc_num, Lag.acc_den, Lag.left_num,
        Lag.left_den];
      repeat' constructor;
      all_goals first
        | exact fun e => absurd ($(mkIdent hlName) e) (by decide)
        | exact fun e => absurd ($(mkIdent hlName) e) (by first | assumption | exact Ne.symm ‹_›)))
  evalTactic pr

end Stacks

/-! ### The flows -/

section Flows

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- A stack outside an update keeps its content: the external-stack form. -/
theorem upd_ext {K : Type} [DecidableEq K] (s : Store K) {A : K} (v : List Bool) {x : K} (h : A ≠ x) :
    (s[A ↦ v]) x = s x := Function.update_of_ne h.symm v s

/-! #### Words between the stacks -/

/-- Move the word on `A` onto the empty `B` through the empty `T`. -/
theorem Lag.move_runs (l : Lag K) (hl : Function.Injective l) {A B T : Reg} (hAB : A ≠ B)
    (hAT : A ≠ T) (hBT : B ≠ T) {Wp : ℕ} (z : ℤ) {s : Store K}
    (hA : s (l A) = enc Wp z) (hB : s (l B) = []) (hT : s (l T) = []) :
    Runs (moveWord (l A) (l B) (l T)) s (s[l A ↦ []][l B ↦ enc Wp z]) (2*Wp+2) :=
  (moveWord_runs (A := l A) (B := l B) (T := l T) (by lag_nodup) (enc Wp z) hA hT).congr
    (by funext k; chain_at k [l A, l B]) (by rw [enc_length])

/-- Copy the word on `A` onto the empty `B` through the empty `T` and `T'`. -/
theorem Lag.copy_runs (l : Lag K) (hl : Function.Injective l) {A B T T' : Reg} (hAB : A ≠ B)
    (hAT : A ≠ T) (hAT' : A ≠ T') (hBT : B ≠ T) (hBT' : B ≠ T') (hTT' : T ≠ T') {Wp : ℕ}
    (z : ℤ) {s : Store K} (hA : s (l A) = enc Wp z) (hB : s (l B) = []) (hT : s (l T) = [])
    (hT' : s (l T') = []) :
    Runs (copyWord (l A) (l B) (l T) (l T')) s (s[l B ↦ enc Wp z]) (3*Wp+3) :=
  (copyWord_runs (A := l A) (B := l B) (T := l T) (T' := l T') (by lag_nodup) hT hT').congr
    (by funext k; chain_at k [l B])
    (by rw [hA, enc_length])

/-- Drop the word on `A`. -/
theorem Lag.dropWord_runs (l : Lag K) {A : Reg} {Wp : ℕ} (z : ℤ) {s : Store K}
    (hA : s (l A) = enc Wp z) : Runs (dropAll (l A)) s (s[l A ↦ []]) (Wp+1) :=
  (dropAll_eq (enc Wp z) hA).congr rfl (by rw [enc_length])

/-- Copy the unary number on `A` onto the empty `B` through the empty `T`. -/
theorem Lag.copyU_runs (l : Lag K) (hl : Function.Injective l) {A B T : Reg} (hAB : A ≠ B)
    (hAT : A ≠ T) (hBT : B ≠ T) {n : ℕ} {s : Store K}
    (hA : s (l A) = unary n) (hB : s (l B) = []) (hT : s (l T) = []) :
    Runs (copyAll (l A) (l B) (l T)) s (s[l B ↦ unary n]) (2*n+2) :=
  (copyAll_runs (l.ne' hl A B hAB) (l.ne' hl A T hAT) (l.ne' hl B T hBT) hT).congr
    (by funext k; chain_at k [l B]) (by rw [hA, length_unary])

/-! #### Reading a record -/

/-- Copy the loop register `i'`, which holds one more than the index of the pass, onto
the index stack of the table and drop the extra cell. -/
def Lag.setIndex (l : Lag K) (i' : Reg) : Flow K :=
  .seq (copyAll (l i') (l .idx) (l .t1)) (drop (l .idx))

theorem Lag.setIndex_runs (l : Lag K) (hl : Function.Injective l) (i' : Reg) (hi : i' ≠ Reg.idx)
    (hi' : i' ≠ Reg.t1) {j : ℕ}
    {s : Store K} (hI : s (l i') = unary (j+1)) (hx : s (l .idx) = []) (hT : s (l .t1) = []) :
    Runs (l.setIndex i') s (s[(l .idx) ↦ unary j]) (2*j+5) := by
  have hne := Lag.ne_all hl
  have hne := Lag.ne_all hl
  have hne := Lag.ne_all hl
  have hne := Lag.ne_all hl
  have e : unary (j+1) = true :: unary j := unary_succ j
  have c1 := l.copyU_runs hl (A := i') (B := .idx) (T := .t1) hi hi' (by decide) (n := j+1) hI hx hT
  have c2 : Runs (drop (l .idx)) (s[(l .idx) ↦ unary (j+1)]) (s[(l .idx) ↦ unary j]) 1 :=
    (drop_runs (l .idx) _).congr (by funext k; chain_at k [(l .idx)]) rfl
  exact (c1.seq c2).congr rfl (by omega)

/-- The transitions of reading a record's point, with at most `k` records. -/
def readPointCost (k Wp : ℕ) : ℕ := Records.readCost k (2*Wp) + (4*Wp+3) + (Wp+1)

/-- Read the point of the record of the pass onto `P`: the record onto the table's
input-output stack, its point onto `P`, and its numerator dropped. -/
def Lag.readPoint (l : Lag K) (P : Reg) : Flow K :=
  .seq (Arith.readFlow l.tb)
    (.seq (Grid.popWord (l .pw) (l .t2) (l .io) (l P) (l .t1)) (dropAll (l .io)))

theorem Lag.readPoint_runs (l : Lag K) (hl : Function.Injective l) (P : Reg) (hPw : P ≠ Reg.pw)
    (hPt2 : P ≠ Reg.t2) (hPio : P ≠ Reg.io) (hPt1 : P ≠ Reg.t1) {Wp k j : ℕ}
    (hj : j < k) {t : ℕ → ℕ} {a : ℕ → ℤ} {s : Store K}
    (hx : s (l .idx) = unary j) (hW : s (l .wid) = unary (2*Wp)) (hpw : s (l .pw) = unary Wp)
    (htab : s (l .tab) = (lagRecords Wp t a k).flatten)
    (hio : s (l .io) = []) (htc : l.TClear s) (hP : s (l P) = []) (ht1 : s (l .t1) = [])
    (ht2 : s (l .t2) = []) :
    Runs (l.readPoint P) s (s[(l .idx) ↦ []][l P ↦ enc Wp (t j)]) (readPointCost j Wp) := by
  have hu' := Lag.update_ne' hl
  have hne := Lag.ne_all hl
  have hPw' : Reg.pw ≠ P := hPw.symm
  have hPt2' : Reg.t2 ≠ P := hPt2.symm
  have hPio' : Reg.io ≠ P := hPio.symm
  have hPt1' : Reg.t1 ≠ P := hPt1.symm
  obtain ⟨hc, hb, hm⟩ := htc
  have hjk : j < (lagRecords Wp t a k).length := by rw [lagRecords_card]; exact hj
  have c1 := readFlow_runs l.tb (l.tb_nodup hl) (2*Wp) (lagRecords Wp t a k)
    (lagRecords_width Wp t a k) j hjk htab hx hW hc hb hm
  simp only [Lag.tb_idx, Lag.tb_io] at c1
  rw [lagRecords_length Wp t a k j hj] at c1
  have e1 : enc Wp ((t j : ℤ)) ++ enc Wp (a j) ++ s (l .io) =
      enc Wp ((t j : ℤ)) ++ enc Wp (a j) := by rw [hio, List.append_nil]
  rw [e1] at c1
  have c2 := popWord_runs (I := (l .pw)) (I' := (l .t2)) (A := (l .io)) (B := (l P)) (T := (l .t1))
    (by lag_nodup) (x := enc Wp ((t j : ℤ))) (rest := enc Wp (a j))
    (s := s[(l .idx) ↦ []][(l .io) ↦ enc Wp ((t j : ℤ)) ++ enc Wp (a j)]) (by simp)
    (by rw [hu' Reg.io Reg.pw (by decide), hu' Reg.idx Reg.pw (by decide), hpw, enc_length])
    (by rw [hu' Reg.io Reg.t2 (by decide), hu' Reg.idx Reg.t2 (by decide)]; exact ht2)
    (by rw [hu' Reg.io Reg.t1 (by decide), hu' Reg.idx Reg.t1 (by decide)]; exact ht1)
  have c2' : Runs (Grid.popWord (l .pw) (l .t2) (l .io) (l P) (l .t1))
      (s[(l .idx) ↦ []][(l .io) ↦ enc Wp ((t j : ℤ)) ++ enc Wp (a j)])
      (s[(l .idx) ↦ []][(l .io) ↦ enc Wp (a j)][(l P) ↦ enc Wp (t j)]) (4*Wp+3) :=
    c2.congr (by
      funext k
      chain_at k [(l .io), (l P)]) (by rw [enc_length])
  have c3 := l.dropWord_runs (A := .io) (Wp := Wp) (a j)
    (s := s[(l .idx) ↦ []][(l .io) ↦ enc Wp (a j)][(l P) ↦ enc Wp (t j)]) (by
      rw [hu' P Reg.io hPio, Function.update_self])
  refine (c1.seq (c2'.seq c3)).congr ?_ (by unfold readPointCost; omega)
  funext k
  chain_at k [(l .idx), (l .io), (l P)]

/-! #### The weight of a point -/

/-- The transitions of multiplying the weight pair by a point at width `Wp`. -/
def mulWeightCost (Wp : ℕ) : ℕ := 2*(3*Wp+3) + (8*Wp+8) + pairMulCost Wp + (4*Wp+4)

/-- Multiply the weight pair by the point on `pj` and its difference to the outer
point on `pt`: the numerators by the point and the denominators by the difference. The
subtraction consumes the two points. -/
def Lag.mulWeight (l : Lag K) : Flow K :=
  .seq (copyWord (l .pj) (l .tn) (l .t1) (l .t2)) (.seq (copyWord (l .pt) (l .pc) (l .t1) (l .t2))
    (.seq (Arith.subInto l.u (l .pj) (l .pc) (l .td) (l .t1))
    (.seq (Arith.pairMul l.u l.wt l.factor l.out (l .t1))
    (Arith.pairMove l.out l.wt (l .t1)))))

theorem Lag.mulWeight_runs (l : Lag K) (hl : Function.Injective l) {Wp : ℕ} (u v x y : ℤ)
    {s : Store K}
    (hpj : s (l .pj) = enc Wp u) (hpt : s (l .pt) = enc Wp v) (hwn : s (l .wn) = enc Wp x)
    (hwd : s (l .wd) = enc Wp y) (hu : l.u.Clear s) (hpc : s (l .pc) = []) (htn : s (l .tn) = [])
    (htd : s (l .td) = []) (hon : s (l .on) = []) (hod : s (l .od) = []) (ht1 : s (l .t1) = [])
    (ht2 : s (l .t2) = []) :
    Runs (l.mulWeight) s
      (s[(l .pj) ↦ []][(l .wn) ↦ enc Wp (x*u)][(l .wd) ↦ enc Wp (y*(u-v))]) (mulWeightCost Wp) := by
  have hu' := Lag.update_ne' hl
  have hne := Lag.ne_all hl
  have c1 := l.copy_runs hl (A := .pj) (B := .tn) (T := .t1) (T' := .t2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) u hpj htn ht1 ht2
  have c2 := l.copy_runs hl (A := .pt) (B := .pc) (T := .t1) (T' := .t2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (Wp := Wp) v
    (s := s[(l .tn) ↦ enc Wp u]) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
  have c3 := subInto_runs l.u (A := (l .pj)) (B := (l .pc)) (C := (l .td)) (T := (l .t1))
    (by lag_nodup) Wp u v
    (s := s[(l .tn) ↦ enc Wp u][(l .pc) ↦ enc Wp v]) (by simp [*]) (by simp [*])
    (Lag.Clear.upd hl (Lag.Clear.upd hl hu (x := Reg.tn) (by decide)) (x := Reg.pc) (by decide)) (by simp [*])
  have c3' : Runs (Arith.subInto l.u (l .pj) (l .pc) (l .td) (l .t1))
      (s[(l .tn) ↦ enc Wp u][(l .pc) ↦ enc Wp v])
      (s[(l .tn) ↦ enc Wp u][(l .pc) ↦ enc Wp v][(l .pj) ↦ []][(l .pc) ↦ []][(l .td) ↦ enc Wp (u-v)])
      (8*Wp+8) :=
    c3.congr (by funext k; chain_at k [(l .td)]) rfl
  have c4 := pairMul_runs l.u l.wt l.factor l.out (l .t1) (by lag_nodup) Wp x y u (u-v)
    (s := s[(l .tn) ↦ enc Wp u][(l .pc) ↦ enc Wp v][(l .pj) ↦ []][(l .pc) ↦ []][(l .td) ↦ enc Wp (u-v)])
    (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
    (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl hu (x := Reg.tn) (by decide)) (x := Reg.pc) (by decide)) (x := Reg.pj) (by decide)) (x := Reg.pc) (by decide)) (x := Reg.td) (by decide)) (by simp [*])
  have c4' : Runs (Arith.pairMul l.u l.wt l.factor l.out (l .t1))
      (s[(l .tn) ↦ enc Wp u][(l .pc) ↦ enc Wp v][(l .pj) ↦ []][(l .pc) ↦ []][(l .td) ↦ enc Wp (u-v)])
      (s[(l .tn) ↦ enc Wp u][(l .pc) ↦ enc Wp v][(l .pj) ↦ []][(l .pc) ↦ []][(l .td) ↦ enc Wp (u-v)]
        [(l .wn) ↦ []][(l .wd) ↦ []][(l .tn) ↦ []][(l .td) ↦ []]
        [(l .on) ↦ enc Wp (x*u)][(l .od) ↦ enc Wp (y*(u-v))]) (pairMulCost Wp) :=
    c4.congr (by funext k; chain_at k [(l .wn), (l .wd), (l .tn), (l .td), (l .on), (l .od)]) rfl
  have c5 := pairMove_runs (a := l.out) (o := l.wt) (T := (l .t1)) (by lag_nodup) Wp (x*u) (y*(u-v))
    (s := s[(l .tn) ↦ enc Wp u][(l .pc) ↦ enc Wp v][(l .pj) ↦ []][(l .pc) ↦ []][(l .td) ↦ enc Wp (u-v)]
      [(l .wn) ↦ []][(l .wd) ↦ []][(l .tn) ↦ []][(l .td) ↦ []]
      [(l .on) ↦ enc Wp (x*u)][(l .od) ↦ enc Wp (y*(u-v))]) (by simp [*]) (by simp [*]) (by simp [*])
  have c5' : Runs (Arith.pairMove l.out l.wt (l .t1))
      (s[(l .tn) ↦ enc Wp u][(l .pc) ↦ enc Wp v][(l .pj) ↦ []][(l .pc) ↦ []][(l .td) ↦ enc Wp (u-v)]
        [(l .wn) ↦ []][(l .wd) ↦ []][(l .tn) ↦ []][(l .td) ↦ []]
        [(l .on) ↦ enc Wp (x*u)][(l .od) ↦ enc Wp (y*(u-v))])
      (s[(l .tn) ↦ enc Wp u][(l .pc) ↦ enc Wp v][(l .pj) ↦ []][(l .pc) ↦ []][(l .td) ↦ enc Wp (u-v)]
        [(l .wn) ↦ []][(l .wd) ↦ []][(l .tn) ↦ []][(l .td) ↦ []]
        [(l .on) ↦ enc Wp (x*u)][(l .od) ↦ enc Wp (y*(u-v))][(l .on) ↦ []][(l .od) ↦ []]
        [(l .wn) ↦ enc Wp (x*u)][(l .wd) ↦ enc Wp (y*(u-v))]) (4*Wp+4) :=
    c5.congr (by funext k; chain_at k [(l .on), (l .od), (l .wn), (l .wd)]) rfl
  refine (c1.seq (c2.seq (c3'.seq (c4'.seq c5')))).congr ?_ (by simp [mulWeightCost]; omega)
  funext k
  chain_at k [(l .pj), (l .wn), (l .wd), (l .tn), (l .td), (l .pc), (l .on), (l .od)]

/-! #### The inner loop -/

/-- The transitions of a pass of the inner loop with at most `k` pairs at width `Wp`. -/
def lagInnerCost (k Wp : ℕ) : ℕ :=
  (2*k+5) + (3*k+3) + 1 + (readPointCost k Wp + mulWeightCost Wp)

/-- Charge the actual record index. The diagonal only drops its index. -/
def innerStepTicks (Wp i j : ℕ) : ℕ :=
  (2*j+5) + (3*min (i+1) (j+1)+3 +
    ((if i = j then j+1 else readPointCost j Wp + mulWeightCost Wp) + 1))

def innerTicks (k Wp i : ℕ) : ℕ :=
  (∑ j ∈ Finset.range k, (innerStepTicks Wp i j + 1)) + k + 2

/-- One pass of the inner loop: set the index; unless the pass is the outer pass, read
the point and multiply the weight pair by it and its difference to the outer point;
otherwise drop the index. -/
def Lag.innerStep (l : Lag K) : Flow K :=
  .seq (l.setIndex .kc)
    (.seq (cmpFlow (l .c2) (l .kc) (l .cx) (l .cxd) (l .ne) (fun o => o != .eq))
      (.test (popCode (l .ne)) (.seq (l.readPoint .pj) l.mulWeight) (dropAll (l .idx))))

theorem Lag.innerStep_runs (l : Lag K) (hl : Function.Injective l) {Wp k i j : ℕ}
    (hjk : j < k) {t : ℕ → ℕ} {a : ℕ → ℤ} {x y : ℤ} {s : Store K}
    (hkc : s (l .kc) = unary (j+1)) (hc2 : s (l .c2) = unary (i+1))
    (hx : s (l .idx) = []) (hW : s (l .wid) = unary (2*Wp)) (hpw : s (l .pw) = unary Wp)
    (htab : s (l .tab) = (lagRecords Wp t a k).flatten)
    (hio : s (l .io) = []) (htc : l.TClear s) (ht1 : s (l .t1) = []) (ht2 : s (l .t2) = [])
    (hpt : s (l .pt) = enc Wp (t i)) (hpj : s (l .pj) = []) (hpc : s (l .pc) = [])
    (hwn : s (l .wn) = enc Wp x) (hwd : s (l .wd) = enc Wp y) (htn : s (l .tn) = [])
    (htd : s (l .td) = []) (hon : s (l .on) = []) (hod : s (l .od) = [])
    (hcx : s (l .cx) = []) (hcxd : s (l .cxd) = []) (hne : s (l .ne) = [])
    (hu : l.u.Clear s) :
    Runs (l.innerStep) s
      (s[(l .idx) ↦ []][(l .wn) ↦ enc Wp (if i = j then x else x * (t j : ℤ))]
        [(l .wd) ↦ enc Wp (if i = j then y else y * ((t j : ℤ) - (t i : ℤ)))])
      (innerStepTicks Wp i j) := by
  have hu' := Lag.update_ne' hl
  have hne := Lag.ne_all hl
  have c1 := l.setIndex_runs hl .kc (by decide) (by decide) (j := j) hkc hx ht1
  have hc : CmpRegs (l .c2) (l .kc) (l .cx) (l .cxd) (l .ne) :=
    ⟨l.ne' hl .c2 .kc (by decide), l.ne' hl .c2 .cx (by decide), l.ne' hl .c2 .cxd (by decide),
      l.ne' hl .c2 .ne (by decide), l.ne' hl .kc .cx (by decide), l.ne' hl .kc .cxd (by decide),
      l.ne' hl .kc .ne (by decide), l.ne' hl .cx .cxd (by decide), l.ne' hl .cx .ne (by decide),
      l.ne' hl .cxd .ne (by decide)⟩
  have c2 := cmpFlow_runs hc (fun o => o != .eq) (x := i+1) (y := j+1)
    (s := s[(l .idx) ↦ unary j]) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
  have eb : ((compare (i+1) (j+1)) != .eq) = decide (i ≠ j) := by
    by_cases h : i = j
    · subst h
      rw [Nat.compare_eq_eq.mpr rfl]
      simp
    · have hc : (compare (i+1) (j+1)) ≠ .eq :=
        fun e => h (Nat.add_right_cancel_iff.mp (Nat.compare_eq_eq.mp e))
      simp [hc, h]
  rw [eb] at c2
  have eio : ∀ (b : Bool), execute (popCode (l .ne))
      (s[(l .idx) ↦ unary j][(l .ne) ↦ b :: s[(l .idx) ↦ unary j] (l .ne)]) =
      (some b, s[(l .idx) ↦ unary j]) := by
    intro b
    simp [popCode, execute]
  by_cases hij : i = j
  · have ebf : decide (i ≠ j) = false := by simp [hij]
    have e : execute (popCode (l .ne))
        (s[(l .idx) ↦ unary j][(l .ne) ↦ decide (i ≠ j) :: s[(l .idx) ↦ unary j] (l .ne)]) =
        (some false, s[(l .idx) ↦ unary j]) := by
      rw [ebf]
      exact eio false
    simp only [innerStepTicks, ite_eq_left hij]
    have cd : Runs (dropAll (l .idx)) (s[(l .idx) ↦ unary j]) (s[(l .idx) ↦ []]) (j+1) :=
      (dropAll_eq (A := (l .idx)) (unary j) (s := s[(l .idx) ↦ unary j]) (by simp)).congr
        (by
          funext k
          chain_at k [(l .idx)]) (by simp)
    refine (c1.seq (c2.seq (Runs.no (p := .seq (l.readPoint .pj) l.mulWeight) e cd))).congr ?_ rfl
    funext k
    chain_at k [(l .idx), (l .ne), (l .wn), (l .wd)]
  · simp only [innerStepTicks, ite_eq_right hij]
    have ebt : decide (i ≠ j) = true := by simp [hij]
    have e : execute (popCode (l .ne))
        (s[(l .idx) ↦ unary j][(l .ne) ↦ decide (i ≠ j) :: s[(l .idx) ↦ unary j] (l .ne)]) =
        (some true, s[(l .idx) ↦ unary j]) := by
      rw [ebt]
      exact eio true
    have c3 := l.readPoint_runs hl .pj (by decide) (by decide) (by decide) (by decide) hjk (Wp := Wp)
      (t := t) (a := a)
      (s := s[(l .idx) ↦ unary j]) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
      (by simp [*]) (htc.upd hl (x := Reg.idx) (by decide)) (by simp [*]) (by simp [*]) (by simp [*])
    have c4 := l.mulWeight_runs hl (Wp := Wp) (u := (t j : ℤ)) (v := (t i : ℤ)) (x := x) (y := y)
      (s := s[(l .idx) ↦ unary j][(l .idx) ↦ []][(l .pj) ↦ enc Wp (t j)]) (by simp [*])
      (by simp [*]) (by simp [*]) (by simp [*]) (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl hu (x := Reg.idx) (by decide)) (x := Reg.idx) (by decide)) (x := Reg.pj) (by decide)) (by simp [*]) (by simp [*])
      (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
    refine (c1.seq (c2.seq (Runs.yes (q := dropAll (l .idx)) e (c3.seq c4)))).congr ?_ rfl
    funext k
    chain_at k [(l .idx), (l .ne), (l .pj), (l .wn), (l .wd), (l .tn), (l .td), (l .pc), (l .on), (l .od)]

/-- The transitions of the inner loop with at most `k` pairs at width `Wp`. -/
def lagInnerLoopCost (k Wp : ℕ) : ℕ := k*(lagInnerCost k Wp+1)+k+2

/-- The inner loop: one pass per pair, over the copy of their number. -/
def Lag.inner (l : Lag K) : Flow K := times (l .kn) (l .kc) (l.innerStep)

/-- The store of inner pass `j` of the outer pass `i`, from the store `s` of the start
of the inner loop: the counters of the loop and the weight pair at the products of
the passes before `j`. -/
def Lag.innerStore (l : Lag K) (s : Store K) (k i j : ℕ) (t : ℕ → ℕ) (Wp : ℕ) : Store K :=
  (((s[(l .kn) ↦ unary (k-j)])[(l .kc) ↦ unary j])[(l .wn) ↦ enc Wp (innerN t i j)])
    [(l .wd) ↦ enc Wp (innerD t i j)]

/-- The store of an inner pass agrees with the base store off the loop's registers. -/
theorem Lag.innerStore_ne (l : Lag K) (hl : Function.Injective l) (s : Store K) (k i j : ℕ) (t : ℕ → ℕ)
    (Wp : ℕ)
    {x : Reg} (hx : x ∉ [Reg.kn, Reg.kc, Reg.wn, Reg.wd]) :
    l.innerStore s k i j t Wp (l x) = s (l x) := by
  simp only [Lag.innerStore]
  rw [Lag.update_of_ne hl (fun e => hx (by simp [e])), Lag.update_of_ne hl (fun e => hx (by simp [e])),
    Lag.update_of_ne hl (fun e => hx (by simp [e])), Lag.update_of_ne hl (fun e => hx (by simp [e]))]

theorem Lag.inner_runs (l : Lag K) (hl : Function.Injective l) {Wp k i : ℕ}
    {t : ℕ → ℕ} {a : ℕ → ℤ} {s : Store K}
    (hkn : s (l .kn) = unary k) (hkc : s (l .kc) = []) (hc2 : s (l .c2) = unary (i+1))
    (hx : s (l .idx) = []) (hW : s (l .wid) = unary (2*Wp)) (hpw : s (l .pw) = unary Wp)
    (htab : s (l .tab) = (lagRecords Wp t a k).flatten)
    (hio : s (l .io) = []) (htc : l.TClear s) (ht1 : s (l .t1) = []) (ht2 : s (l .t2) = [])
    (hpt : s (l .pt) = enc Wp (t i)) (hwn : s (l .wn) = enc Wp 1) (hwd : s (l .wd) = enc Wp 1)
    (hpj : s (l .pj) = []) (hpc : s (l .pc) = []) (htn : s (l .tn) = []) (htd : s (l .td) = [])
    (hon : s (l .on) = []) (hod : s (l .od) = []) (hcx : s (l .cx) = []) (hcxd : s (l .cxd) = [])
    (hne : s (l .ne) = []) (hu : l.u.Clear s) :
    Runs (l.inner) s (s[(l .wn) ↦ enc Wp (lagNum t k i)][(l .wd) ↦ enc Wp (lagDen t k i)])
      (innerTicks k Wp i) := by
  have hu' := Lag.update_ne' hl
  have hne := Lag.ne_all hl
  let S : ℕ → Store K := fun j => l.innerStore s k i j t Wp
  have body : ∀ j < k, Runs (l.innerStep) ((S j)[(l .kn) ↦ unary (k-j-1)][(l .kc) ↦ unary (j+1)])
      (S (j+1)) (innerStepTicks Wp i j) := by
    intro j hj
    have r := l.innerStep_runs hl hj (i := i) (Wp := Wp) (t := t) (a := a)
      (x := innerN t i j) (y := innerD t i j)
      (s := (S j)[(l .kn) ↦ unary (k-j-1)][(l .kc) ↦ unary (j+1)])
      (hkc := by simp [S, Lag.innerStore, *]) (hc2 := by simp [S, Lag.innerStore, *])
      (hx := by simp [S, Lag.innerStore, *]) (hW := by simp [S, Lag.innerStore, *])
      (hpw := by simp [S, Lag.innerStore, *]) (htab := by simp [S, Lag.innerStore, *])
      (hio := by simp [S, Lag.innerStore, *])
      (htc := Lag.TClear.ext htc (fun x hx => by
        simp only [S]
        rw [Lag.update_ne' hl Reg.kc x (fun e => Reg.tcnt_disj_k x hx (by simp [e])),
          Lag.update_ne' hl Reg.kn x (fun e => Reg.tcnt_disj_k x hx (by simp [e])),
          Lag.innerStore_ne l hl s k i j t Wp (Reg.tcnt_disj_k x hx)]))
      (ht1 := by simp [S, Lag.innerStore, *]) (ht2 := by simp [S, Lag.innerStore, *])
      (hpt := by simp [S, Lag.innerStore, *]) (hpj := by simp [S, Lag.innerStore, *])
      (hpc := by simp [S, Lag.innerStore, *]) (hwn := by simp [S, Lag.innerStore, *])
      (hwd := by simp [S, Lag.innerStore, *]) (htn := by simp [S, Lag.innerStore, *])
      (htd := by simp [S, Lag.innerStore, *]) (hon := by simp [S, Lag.innerStore, *])
      (hod := by simp [S, Lag.innerStore, *]) (hcx := by simp [S, Lag.innerStore, *])
      (hcxd := by simp [S, Lag.innerStore, *]) (hne := by simp [S, Lag.innerStore, *])
      (hu := Lag.Clear.ext hu (fun x hx => by
        simp only [S]
        rw [Lag.update_ne' hl Reg.kc x (fun e => Reg.unit_disj_k x hx (by simp [e])),
          Lag.update_ne' hl Reg.kn x (fun e => Reg.unit_disj_k x hx (by simp [e])),
          Lag.innerStore_ne l hl s k i j t Wp (Reg.unit_disj_k x hx)]))
    refine r.congr ?_ rfl
    funext kk
    have e1 := innerN_step (t := t) (i := i) (j := j)
    have e2 := innerD_step (t := t) (i := i) (j := j)
    have ekk : k - j - 1 = k - (j+1) := by omega
    simp only [S, Lag.innerStore, e1, e2]
    chain_at kk [(l .kn), (l .kc), (l .idx), (l .wn), (l .wd)]
  have hne : (l .kn) ≠ (l .kc) := l.ne' hl .kn .kc (by decide)
  have loop := Grid.times_loop_exact hne k S (innerStepTicks Wp i)
    (fun j _ => by simp [S, Lag.innerStore, Lag.update_ne' hl]) (fun j _ => by simp [S, Lag.innerStore, Lag.update_ne' hl]) body
  have start : S 0 = s := by
    funext kk
    simp only [S, Lag.innerStore, innerN_zero, innerD_zero]
    chain_at kk [(l .kn), (l .kc), (l .wn), (l .wd)]
  rw [start] at loop
  refine loop.congr ?_ rfl
  · funext kk
    simp only [S, Lag.innerStore, innerN_end, innerD_end]
    chain_at kk [(l .kn), (l .kc), (l .wn), (l .wd)]

/-! #### The outer loop -/

/-- The transitions of reading the record of the outer pass, with at most `k` records
at width `Wp`. -/
def readRecordCost (k Wp : ℕ) : ℕ := (2*k+5) + Records.readCost k (2*Wp) + 2*(4*Wp+3)

/-- Read the point and the numerator of the record of the outer pass. -/
def Lag.readRecord (l : Lag K) : Flow K :=
  .seq (l.setIndex .c2) (.seq (Arith.readFlow l.tb)
    (.seq (Grid.popWord (l .pw) (l .t2) (l .io) (l .pt) (l .t1))
      (Grid.popWord (l .pw) (l .t2) (l .io) (l .bn) (l .t1))))

theorem Lag.readRecord_runs (l : Lag K) (hl : Function.Injective l) {Wp k i : ℕ}
    (hik : i < k) {t : ℕ → ℕ} {a : ℕ → ℤ} {s : Store K}
    (hc2 : s (l .c2) = unary (i+1)) (hx : s (l .idx) = []) (hW : s (l .wid) = unary (2*Wp))
    (hpw : s (l .pw) = unary Wp) (htab : s (l .tab) = (lagRecords Wp t a k).flatten)
    (hio : s (l .io) = []) (htc : l.TClear s) (ht1 : s (l .t1) = []) (ht2 : s (l .t2) = [])
    (hpt : s (l .pt) = []) (hbn : s (l .bn) = []) :
    Runs (l.readRecord) s
      (s[(l .idx) ↦ []][(l .pt) ↦ enc Wp (t i)][(l .bn) ↦ enc Wp (a i)]) (readRecordCost i Wp) := by
  have hu' := Lag.update_ne' hl
  have hne := Lag.ne_all hl
  obtain ⟨hc, hb, hm⟩ := htc
  have hjk : i < (lagRecords Wp t a k).length := by rw [lagRecords_card]; exact hik
  have c1 := l.setIndex_runs hl .c2 (by decide) (by decide) (j := i) hc2 hx ht1
  have c2 := readFlow_runs l.tb (l.tb_nodup hl) (2*Wp) (lagRecords Wp t a k)
    (lagRecords_width Wp t a k) i hjk (s := s[(l .idx) ↦ unary i]) (by simp [*]) (by simp [*])
    (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
  simp only [Lag.tb_idx, Lag.tb_io] at c2
  rw [lagRecords_length Wp t a k i hik] at c2
  have e1 : enc Wp ((t i : ℤ)) ++ enc Wp (a i) ++ s[(l .idx) ↦ unary i] (l .io) =
      enc Wp ((t i : ℤ)) ++ enc Wp (a i) := by
    rw [hu' Reg.idx Reg.io (by decide), hio, List.append_nil]
  rw [e1] at c2
  have c3 := popWord_runs (I := (l .pw)) (I' := (l .t2)) (A := (l .io)) (B := (l .pt)) (T := (l .t1))
    (by lag_nodup) (x := enc Wp ((t i : ℤ))) (rest := enc Wp (a i))
    (s := s[(l .idx) ↦ unary i][(l .idx) ↦ []][(l .io) ↦ enc Wp ((t i : ℤ)) ++ enc Wp (a i)])
    (by simp [*]) (by simp [enc_length, *]) (by simp [*]) (by simp [*])
  have c3' : Runs (Grid.popWord (l .pw) (l .t2) (l .io) (l .pt) (l .t1))
      (s[(l .idx) ↦ unary i][(l .idx) ↦ []][(l .io) ↦ enc Wp ((t i : ℤ)) ++ enc Wp (a i)])
      (s[(l .idx) ↦ unary i][(l .idx) ↦ []][(l .io) ↦ enc Wp (a i)][(l .pt) ↦ enc Wp ((t i : ℤ))])
      (4*Wp+3) :=
    c3.congr (by
      funext k
      chain_at k [(l .io), (l .pt)]) (by rw [enc_length])
  have c4 := popWord_runs (I := (l .pw)) (I' := (l .t2)) (A := (l .io)) (B := (l .bn)) (T := (l .t1))
    (by lag_nodup) (x := enc Wp (a i)) (rest := [])
    (s := s[(l .idx) ↦ unary i][(l .idx) ↦ []][(l .io) ↦ enc Wp (a i)][(l .pt) ↦ enc Wp ((t i : ℤ))])
    (by rw [hu' Reg.pt Reg.io (by decide), Function.update_self, List.append_nil])
    (by simp [enc_length, *]) (by simp [*]) (by simp [*])
  have c4' : Runs (Grid.popWord (l .pw) (l .t2) (l .io) (l .bn) (l .t1))
      (s[(l .idx) ↦ unary i][(l .idx) ↦ []][(l .io) ↦ enc Wp (a i)][(l .pt) ↦ enc Wp ((t i : ℤ))])
      (s[(l .idx) ↦ unary i][(l .idx) ↦ []][(l .io) ↦ []][(l .pt) ↦ enc Wp ((t i : ℤ))]
        [(l .bn) ↦ enc Wp (a i)])
      (4*Wp+3) :=
    c4.congr (by
      funext k
      chain_at k [(l .io), (l .bn)]) (by rw [enc_length])
  refine (c1.seq (c2.seq (c3'.seq c4'))).congr ?_ (by unfold readRecordCost; omega)
  funext k
  chain_at k [(l .idx), (l .io), (l .pt), (l .bn)]

/-- Start the weight pair at one. -/
def Lag.oneWeight (l : Lag K) : Flow K :=
  .seq (zeroWord (l .qw) (l .t2) (l .wn)) (.seq (put (l .wn) true)
    (.seq (zeroWord (l .qw) (l .t2) (l .wd)) (put (l .wd) true)))

/-- The transitions of starting the weight pair. -/
def oneWeightCost (Wp : ℕ) : ℕ := 2*(3*(Wp-1)+2+1)

theorem Lag.oneWeight_runs (l : Lag K) (hl : Function.Injective l) {Wp : ℕ} (hWp : 1 ≤ Wp)
    {s : Store K} (hqw : s (l .qw) = unary (Wp-1)) (hwn : s (l .wn) = []) (hwd : s (l .wd) = [])
    (ht2 : s (l .t2) = []) :
    Runs (l.oneWeight) s (s[(l .wn) ↦ enc Wp 1][(l .wd) ↦ enc Wp 1]) (oneWeightCost Wp) := by
  have hne := Lag.ne_all hl
  have e : enc Wp 1 = true :: List.replicate (Wp-1) false := by
    rw [← Nat.sub_add_cancel hWp]
    exact enc_one _
  have e0 : List.replicate (Wp-1) false ++ s (l .wn) = List.replicate (Wp-1) false := by
    rw [hwn, List.append_nil]
  have e0' : List.replicate (Wp-1) false ++ s (l .wd) = List.replicate (Wp-1) false := by
    rw [hwd, List.append_nil]
  have c1 : Runs (zeroWord (l .qw) (l .t2) (l .wn)) s
      (s[(l .wn) ↦ List.replicate (Wp-1) false]) (3*(Wp-1)+2) :=
    (zeroWord_runs (W := (l .qw)) (W' := (l .t2)) (A := (l .wn)) (by lag_nodup) (Wp-1) hqw ht2).congr
      (by funext k; chain_at k [(l .wn)]) rfl
  have c2 : Runs (put (l .wn) true) (s[(l .wn) ↦ List.replicate (Wp-1) false])
      (s[(l .wn) ↦ enc Wp 1]) 1 :=
    (put_runs (l .wn) true _).congr (by funext k; chain_at k [(l .wn)]) rfl
  have c3 : Runs (zeroWord (l .qw) (l .t2) (l .wd)) (s[(l .wn) ↦ enc Wp 1])
      (s[(l .wn) ↦ enc Wp 1][(l .wd) ↦ List.replicate (Wp-1) false]) (3*(Wp-1)+2) :=
    (zeroWord_runs (W := (l .qw)) (W' := (l .t2)) (A := (l .wd)) (by lag_nodup) (Wp-1)
      (s := s[(l .wn) ↦ enc Wp 1]) (by simp [*]) (by simp [*])).congr
      (by funext k; chain_at k [(l .wd)]) rfl
  have c4 : Runs (put (l .wd) true) (s[(l .wn) ↦ enc Wp 1][(l .wd) ↦ List.replicate (Wp-1) false])
      (s[(l .wn) ↦ enc Wp 1][(l .wd) ↦ enc Wp 1]) 1 :=
    (put_runs (l .wd) true _).congr (by funext k; chain_at k [(l .wd)]) rfl
  exact (c1.seq (c2.seq (c3.seq c4))).congr (by funext k; chain_at k [(l .wn), (l .wd)])
    (by simp [oneWeightCost]; omega)

/-- The transitions of adding the term of the pass at width `Wp`. -/
def addTermCost (Wp : ℕ) : ℕ := (3*Wp+3) + pairMulCost Wp + pairAddCost Wp + (4*Wp+4) + (Wp+1)

/-- Add the term of the pass to the accumulator: the outer numerator over the common
denominator, times the weight. -/
def Lag.addTerm (l : Lag K) : Flow K :=
  .seq (copyWord (l .den) (l .cd) (l .t1) (l .t2))
    (.seq (Arith.pairMul l.u l.left l.wt l.factor (l .t1))
    (.seq (Arith.pairAdd l.u l.acc l.factor l.out (l .xx) (l .t1) (l .t2))
    (.seq (Arith.pairMove l.out l.acc (l .t1)) (dropAll (l .pt)))))

theorem Lag.addTerm_runs (l : Lag K) (hl : Function.Injective l) {Wp : ℕ} (p v c g d N D : ℤ)
    {s : Store K}
    (hpt : s (l .pt) = enc Wp v) (hbn : s (l .bn) = enc Wp p) (hcd : s (l .cd) = [])
    (hden : s (l .den) = enc Wp c) (hwn : s (l .wn) = enc Wp g) (hwd : s (l .wd) = enc Wp d)
    (han : s (l .an) = enc Wp N) (had : s (l .ad) = enc Wp D) (htn : s (l .tn) = [])
    (htd : s (l .td) = []) (hon : s (l .on) = []) (hod : s (l .od) = []) (hxx : s (l .xx) = [])
    (hu : l.u.Clear s) (ht1 : s (l .t1) = []) (ht2 : s (l .t2) = []) :
    Runs (l.addTerm) s
      (s[(l .pt) ↦ []][(l .bn) ↦ []][(l .wn) ↦ []][(l .wd) ↦ []]
        [(l .an) ↦ enc Wp (N*(c*d) + p*g*D)][(l .ad) ↦ enc Wp (D*(c*d))]) (addTermCost Wp) := by
  have hu' := Lag.update_ne' hl
  have hne := Lag.ne_all hl
  have c1 := l.copy_runs hl (A := .den) (B := .cd) (T := .t1) (T' := .t2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) c hden hcd ht1 ht2
  have c2 := pairMul_runs l.u l.left l.wt l.factor (l .t1) (by lag_nodup) Wp p c g d
    (s := s[(l .cd) ↦ enc Wp c]) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
    (Lag.Clear.upd hl hu (x := Reg.cd) (by decide)) (by simp [*])
  have c2' : Runs (Arith.pairMul l.u l.left l.wt l.factor (l .t1)) (s[(l .cd) ↦ enc Wp c])
      (s[(l .cd) ↦ enc Wp c][(l .bn) ↦ []][(l .cd) ↦ []][(l .wn) ↦ []][(l .wd) ↦ []]
        [(l .tn) ↦ enc Wp (p*g)][(l .td) ↦ enc Wp (c*d)]) (pairMulCost Wp) :=
    c2.congr (by funext k; chain_at k [(l .bn), (l .cd), (l .wn), (l .wd), (l .tn), (l .td)]) rfl
  have c3 := pairAdd_runs l.u l.acc l.factor l.out (l .xx) (l .t1) (l .t2) (by lag_nodup) Wp N D (p*g) (c*d)
    (s := s[(l .cd) ↦ enc Wp c][(l .bn) ↦ []][(l .cd) ↦ []][(l .wn) ↦ []][(l .wd) ↦ []]
      [(l .tn) ↦ enc Wp (p*g)][(l .td) ↦ enc Wp (c*d)]) (by simp [*]) (by simp [*]) (by simp [*])
    (by simp [*])
    (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl hu (x := Reg.cd) (by decide)) (x := Reg.bn) (by decide)) (x := Reg.cd) (by decide)) (x := Reg.wn) (by decide)) (x := Reg.wd) (by decide)) (x := Reg.tn) (by decide)) (x := Reg.td) (by decide)) (by simp [*]) (by simp [*]) (by simp [*])
  have c3' : Runs (Arith.pairAdd l.u l.acc l.factor l.out (l .xx) (l .t1) (l .t2))
      (s[(l .cd) ↦ enc Wp c][(l .bn) ↦ []][(l .cd) ↦ []][(l .wn) ↦ []][(l .wd) ↦ []]
        [(l .tn) ↦ enc Wp (p*g)][(l .td) ↦ enc Wp (c*d)])
      (s[(l .cd) ↦ enc Wp c][(l .bn) ↦ []][(l .cd) ↦ []][(l .wn) ↦ []][(l .wd) ↦ []]
        [(l .tn) ↦ enc Wp (p*g)][(l .td) ↦ enc Wp (c*d)][(l .tn) ↦ []][(l .td) ↦ []][(l .an) ↦ []]
        [(l .ad) ↦ []][(l .on) ↦ enc Wp (N*(c*d) + p*g*D)][(l .od) ↦ enc Wp (D*(c*d))])
      (pairAddCost Wp) :=
    c3.congr (by
      funext k
      chain_at k [(l .tn), (l .td), (l .an), (l .ad), (l .on), (l .od)]) rfl
  have c4 := pairMove_runs (a := l.out) (o := l.acc) (T := (l .t1)) (by lag_nodup) Wp (N*(c*d) + p*g*D)
    (D*(c*d))
    (s := s[(l .cd) ↦ enc Wp c][(l .bn) ↦ []][(l .cd) ↦ []][(l .wn) ↦ []][(l .wd) ↦ []]
      [(l .tn) ↦ enc Wp (p*g)][(l .td) ↦ enc Wp (c*d)][(l .tn) ↦ []][(l .td) ↦ []][(l .an) ↦ []]
      [(l .ad) ↦ []][(l .on) ↦ enc Wp (N*(c*d) + p*g*D)][(l .od) ↦ enc Wp (D*(c*d))])
    (by simp [*]) (by simp [*]) (by simp [*])
  have c4' : Runs (Arith.pairMove l.out l.acc (l .t1))
      (s[(l .cd) ↦ enc Wp c][(l .bn) ↦ []][(l .cd) ↦ []][(l .wn) ↦ []][(l .wd) ↦ []]
        [(l .tn) ↦ enc Wp (p*g)][(l .td) ↦ enc Wp (c*d)][(l .tn) ↦ []][(l .td) ↦ []][(l .an) ↦ []]
        [(l .ad) ↦ []][(l .on) ↦ enc Wp (N*(c*d) + p*g*D)][(l .od) ↦ enc Wp (D*(c*d))])
      (s[(l .cd) ↦ enc Wp c][(l .bn) ↦ []][(l .cd) ↦ []][(l .wn) ↦ []][(l .wd) ↦ []]
        [(l .tn) ↦ enc Wp (p*g)][(l .td) ↦ enc Wp (c*d)][(l .tn) ↦ []][(l .td) ↦ []][(l .an) ↦ []]
        [(l .ad) ↦ []][(l .on) ↦ enc Wp (N*(c*d) + p*g*D)][(l .od) ↦ enc Wp (D*(c*d))]
        [(l .on) ↦ []][(l .od) ↦ []][(l .an) ↦ enc Wp (N*(c*d) + p*g*D)][(l .ad) ↦ enc Wp (D*(c*d))])
      (4*Wp+4) :=
    c4.congr (by funext k; chain_at k [(l .on), (l .od), (l .an), (l .ad)]) rfl
  have c5 := l.dropWord_runs (A := .pt) (Wp := Wp) v
    (s := s[(l .cd) ↦ enc Wp c][(l .bn) ↦ []][(l .cd) ↦ []][(l .wn) ↦ []][(l .wd) ↦ []]
      [(l .tn) ↦ enc Wp (p*g)][(l .td) ↦ enc Wp (c*d)][(l .tn) ↦ []][(l .td) ↦ []][(l .an) ↦ []]
      [(l .ad) ↦ []][(l .on) ↦ enc Wp (N*(c*d) + p*g*D)][(l .od) ↦ enc Wp (D*(c*d))]
      [(l .on) ↦ []][(l .od) ↦ []][(l .an) ↦ enc Wp (N*(c*d) + p*g*D)][(l .ad) ↦ enc Wp (D*(c*d))])
    (by simp [*])
  refine (c1.seq (c2'.seq (c3'.seq (c4'.seq c5)))).congr ?_ (by simp [addTermCost]; omega)
  funext k
  chain_at k [(l .pt), (l .bn), (l .cd), (l .wn), (l .wd), (l .tn), (l .td), (l .an), (l .ad), (l .on), (l .od)]

/-- The transitions of a pass of the outer loop with at most `k` pairs at width `Wp`. -/
def lagOuterCost (k Wp : ℕ) : ℕ :=
  readRecordCost k Wp + oneWeightCost Wp + lagInnerLoopCost k Wp + addTermCost Wp

def outerStepTicks (k Wp i : ℕ) : ℕ :=
  readRecordCost i Wp + (oneWeightCost Wp + (innerTicks k Wp i + addTermCost Wp))

def outerTicks (k Wp : ℕ) : ℕ :=
  (∑ i ∈ Finset.range k, (outerStepTicks k Wp i + 1)) + k + 2

/-- One pass of the outer loop: read the record of the pass, start the weight pair at
one, run the inner loop, and add the term to the accumulator. -/
def Lag.outerStep (l : Lag K) : Flow K :=
  .seq (l.readRecord) (.seq (l.oneWeight) (.seq (l.inner) (l.addTerm)))

theorem Lag.outerStep_runs (l : Lag K) (hl : Function.Injective l) {Wp k i : ℕ}
    (hik : i < k) (hWp : 1 ≤ Wp) {t : ℕ → ℕ} {a : ℕ → ℤ} {c N D : ℤ} {s : Store K}
    (hcnt : s (l .cnt) = unary (k-i-1)) (hc2 : s (l .c2) = unary (i+1)) (hkn : s (l .kn) = unary k)
    (hkc : s (l .kc) = []) (hqw : s (l .qw) = unary (Wp-1)) (hden : s (l .den) = enc Wp c)
    (hx : s (l .idx) = []) (hW : s (l .wid) = unary (2*Wp)) (hpw : s (l .pw) = unary Wp)
    (htab : s (l .tab) = (lagRecords Wp t a k).flatten)
    (hio : s (l .io) = []) (htc : l.TClear s) (ht1 : s (l .t1) = []) (ht2 : s (l .t2) = [])
    (han : s (l .an) = enc Wp N) (had : s (l .ad) = enc Wp D)
    (hpt : s (l .pt) = []) (hbn : s (l .bn) = []) (hpj : s (l .pj) = []) (hpc : s (l .pc) = [])
    (hcd : s (l .cd) = []) (hwn : s (l .wn) = []) (hwd : s (l .wd) = []) (htn : s (l .tn) = [])
    (htd : s (l .td) = []) (hon : s (l .on) = []) (hod : s (l .od) = []) (hxx : s (l .xx) = [])
    (hcx : s (l .cx) = []) (hcxd : s (l .cxd) = []) (hne : s (l .ne) = []) (hu : l.u.Clear s) :
    Runs (l.outerStep) s
      (s[(l .cnt) ↦ unary (k-i-1)][(l .c2) ↦ unary (i+1)]
        [(l .an) ↦ enc Wp (N*(c*lagDen t k i) + a i * lagNum t k i * D)]
        [(l .ad) ↦ enc Wp (D*(c*lagDen t k i))])
      (outerStepTicks k Wp i) := by
  have hu' := Lag.update_ne' hl
  have hne := Lag.ne_all hl
  have c1 := l.readRecord_runs hl hik hc2 hx hW hpw htab hio htc ht1 ht2 hpt hbn
  have c2 := l.oneWeight_runs hl hWp (Wp := Wp)
    (s := s[(l .idx) ↦ []][(l .pt) ↦ enc Wp (t i)][(l .bn) ↦ enc Wp (a i)])
    (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
  have c3 := l.inner_runs hl (i := i) (Wp := Wp) (t := t) (a := a)
    (s := s[(l .idx) ↦ []][(l .pt) ↦ enc Wp (t i)][(l .bn) ↦ enc Wp (a i)][(l .wn) ↦ enc Wp 1]
      [(l .wd) ↦ enc Wp 1])
    (hkn := by simp [*]) (hkc := by simp [*]) (hc2 := by simp [*]) (hx := by simp [*])
    (hW := by simp [*]) (hpw := by simp [*]) (htab := by simp [*]) (hio := by simp [*])
    (htc := (((((htc.upd hl (x := Reg.idx) (by decide)).upd hl (x := Reg.pt) (by decide)).upd hl (x := Reg.bn) (by decide)).upd hl (x := Reg.wn) (by decide)).upd hl (x := Reg.wd) (by decide)))
    (ht1 := by simp [*]) (ht2 := by simp [*]) (hpt := by simp [*]) (hwn := by simp [*])
    (hwd := by simp [*]) (hpj := by simp [*]) (hpc := by simp [*]) (htn := by simp [*])
    (htd := by simp [*]) (hon := by simp [*]) (hod := by simp [*]) (hcx := by simp [*])
    (hcxd := by simp [*]) (hne := by simp [*])
    (hu := (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl hu (x := Reg.idx) (by decide)) (x := Reg.pt) (by decide)) (x := Reg.bn) (by decide)) (x := Reg.wn) (by decide)) (x := Reg.wd) (by decide)))
  have c4 := l.addTerm_runs hl (Wp := Wp) (p := a i) (v := (t i : ℤ)) (c := c) (g := lagNum t k i)
    (d := lagDen t k i) (N := N) (D := D)
    (s := s[(l .idx) ↦ []][(l .pt) ↦ enc Wp (t i)][(l .bn) ↦ enc Wp (a i)][(l .wn) ↦ enc Wp 1]
      [(l .wd) ↦ enc Wp 1][(l .wn) ↦ enc Wp (lagNum t k i)][(l .wd) ↦ enc Wp (lagDen t k i)])
    (hpt := by simp [*]) (hbn := by simp [*]) (hcd := by simp [*])
    (hden := by simp [*]) (hwn := by simp [*]) (hwd := by simp [*]) (han := by simp [*])
    (had := by simp [*]) (htn := by simp [*]) (htd := by simp [*]) (hon := by simp [*])
    (hod := by simp [*]) (hxx := by simp [*])
    (hu := (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl
      (Lag.Clear.upd hl (Lag.Clear.upd hl hu (x := Reg.idx) (by decide)) (x := Reg.pt) (by decide))
      (x := Reg.bn) (by decide)) (x := Reg.wn) (by decide)) (x := Reg.wd) (by decide)) (x := Reg.wn) (by decide))
      (x := Reg.wd) (by decide)))
    (ht1 := by simp [*]) (ht2 := by simp [*])
  refine (c1.seq (c2.seq (c3.seq c4))).congr ?_ rfl
  funext k
  chain_at k [(l .idx), (l .pt), (l .bn), (l .wn), (l .wd), (l .cnt), (l .c2), (l .an), (l .ad)]

/-- The transitions of the outer loop with at most `k` pairs at width `Wp`. -/
def lagOuterLoopCost (k Wp : ℕ) : ℕ := k*(lagOuterCost k Wp+1)+k+2

/-- The store of outer pass `i`, from the store `s` of the start of the loop: the
counters of the loop and the accumulator at the pairs of the passes before `i`. -/
def Lag.outerStore (l : Lag K) (s : Store K) (k i : ℕ) (t : ℕ → ℕ) (a : ℕ → ℤ) (c : ℤ)
    (Wp : ℕ) : Store K :=
  (((s[(l .cnt) ↦ unary (k-i)])[(l .c2) ↦ unary i])[(l .an) ↦ enc Wp (lagAccN t a c k i)])
    [(l .ad) ↦ enc Wp (lagAccD t a c k i)]

/-- The store of an outer pass agrees with the base store off the loop's registers. -/
theorem Lag.outerStore_ne (l : Lag K) (hl : Function.Injective l) (s : Store K) (k i : ℕ) (t : ℕ → ℕ)
    (a : ℕ → ℤ)
    (c : ℤ) (Wp : ℕ) {x : Reg} (hx : x ∉ [Reg.cnt, Reg.c2, Reg.an, Reg.ad]) :
    l.outerStore s k i t a c Wp (l x) = s (l x) := by
  simp only [Lag.outerStore]
  rw [Lag.update_of_ne hl (fun e => hx (by simp [e])), Lag.update_of_ne hl (fun e => hx (by simp [e])),
    Lag.update_of_ne hl (fun e => hx (by simp [e])), Lag.update_of_ne hl (fun e => hx (by simp [e]))]

/-- The outer loop: one pass per pair. -/
def Lag.outer (l : Lag K) : Flow K := times (l .cnt) (l .c2) (l.outerStep)

theorem Lag.outer_runs (l : Lag K) (hl : Function.Injective l) {Wp k : ℕ} (hWp : 1 ≤ Wp)
    {t : ℕ → ℕ} {a : ℕ → ℤ} {c : ℤ} {s : Store K}
    (hcnt : s (l .cnt) = unary k) (hc2 : s (l .c2) = []) (hkn : s (l .kn) = unary k)
    (hkc : s (l .kc) = []) (hqw : s (l .qw) = unary (Wp-1)) (hden : s (l .den) = enc Wp c)
    (hx : s (l .idx) = []) (hW : s (l .wid) = unary (2*Wp)) (hpw : s (l .pw) = unary Wp)
    (htab : s (l .tab) = (lagRecords Wp t a k).flatten)
    (hio : s (l .io) = []) (htc : l.TClear s) (ht1 : s (l .t1) = []) (ht2 : s (l .t2) = [])
    (han : s (l .an) = enc Wp 0) (had : s (l .ad) = enc Wp 1)
    (hpt : s (l .pt) = []) (hbn : s (l .bn) = []) (hpj : s (l .pj) = []) (hpc : s (l .pc) = [])
    (hcd : s (l .cd) = []) (hwn : s (l .wn) = []) (hwd : s (l .wd) = []) (htn : s (l .tn) = [])
    (htd : s (l .td) = []) (hon : s (l .on) = []) (hod : s (l .od) = []) (hxx : s (l .xx) = [])
    (hcx : s (l .cx) = []) (hcxd : s (l .cxd) = []) (hne : s (l .ne) = []) (hu : l.u.Clear s) :
    Runs (l.outer) s (s[(l .an) ↦ enc Wp (lagAccN t a c k k)][(l .ad) ↦ enc Wp (lagAccD t a c k k)])
      (outerTicks k Wp) := by
  have hu' := Lag.update_ne' hl
  have hne := Lag.ne_all hl
  let S : ℕ → Store K := fun i => l.outerStore s k i t a c Wp
  have body : ∀ i < k, Runs (l.outerStep) ((S i)[(l .cnt) ↦ unary (k-i-1)][(l .c2) ↦ unary (i+1)])
      (S (i+1)) (outerStepTicks k Wp i) := by
    intro i hi
    have r := l.outerStep_runs hl hi hWp (Wp := Wp) (t := t) (a := a) (c := c)
      (N := lagAccN t a c k i)
      (D := lagAccD t a c k i) (s := (S i)[(l .cnt) ↦ unary (k-i-1)][(l .c2) ↦ unary (i+1)])
      (hcnt := by simp [S, Lag.outerStore, *]) (hc2 := by simp [S, Lag.outerStore, *])
      (hkn := by simp [S, Lag.outerStore, *]) (hkc := by simp [S, Lag.outerStore, *])
      (hqw := by simp [S, Lag.outerStore, *]) (hden := by simp [S, Lag.outerStore, *])
      (hx := by simp [S, Lag.outerStore, *]) (hW := by simp [S, Lag.outerStore, *])
      (hpw := by simp [S, Lag.outerStore, *])
      (htab := by simp [S, Lag.outerStore, *]) (hio := by simp [S, Lag.outerStore, *])
      (htc := Lag.TClear.ext htc (fun x hx => by
        simp only [S]
        rw [Lag.update_ne' hl Reg.c2 x (fun e => Reg.tcnt_disj_c x hx (by simp [e])),
          Lag.update_ne' hl Reg.cnt x (fun e => Reg.tcnt_disj_c x hx (by simp [e])),
          Lag.outerStore_ne l hl s k i t a c Wp (Reg.tcnt_disj_c x hx)]))
      (ht1 := by simp [S, Lag.outerStore, *])
      (ht2 := by simp [S, Lag.outerStore, *]) (han := by simp [S, Lag.outerStore, *])
      (had := by simp [S, Lag.outerStore, *]) (hpt := by simp [S, Lag.outerStore, *])
      (hbn := by simp [S, Lag.outerStore, *]) (hpj := by simp [S, Lag.outerStore, *])
      (hpc := by simp [S, Lag.outerStore, *]) (hcd := by simp [S, Lag.outerStore, *])
      (hwn := by simp [S, Lag.outerStore, *]) (hwd := by simp [S, Lag.outerStore, *])
      (htn := by simp [S, Lag.outerStore, *]) (htd := by simp [S, Lag.outerStore, *])
      (hon := by simp [S, Lag.outerStore, *]) (hod := by simp [S, Lag.outerStore, *])
      (hxx := by simp [S, Lag.outerStore, *]) (hcx := by simp [S, Lag.outerStore, *])
      (hcxd := by simp [S, Lag.outerStore, *]) (hne := by simp [S, Lag.outerStore, *])
      (hu := Lag.Clear.ext hu (fun x hx => by
        simp only [S]
        rw [Lag.update_ne' hl Reg.c2 x (fun e => Reg.unit_disj_c x hx (by simp [e])),
          Lag.update_ne' hl Reg.cnt x (fun e => Reg.unit_disj_c x hx (by simp [e])),
          Lag.outerStore_ne l hl s k i t a c Wp (Reg.unit_disj_c x hx)]))
    refine r.congr ?_ rfl
    funext kk
    have ek : k - i - 1 = k - (i+1) := by omega
    simp only [S, Lag.outerStore, lagAccN, lagAccD]
    chain_at kk [(l .cnt), (l .c2), (l .an), (l .ad)]
  have hne : (l .cnt) ≠ (l .c2) := l.ne' hl .cnt .c2 (by decide)
  have loop := Grid.times_loop_exact hne k S (outerStepTicks k Wp)
    (fun i _ => by simp [S, Lag.outerStore, Lag.update_ne' hl]) (fun i _ => by simp [S, Lag.outerStore, Lag.update_ne' hl]) body
  have start : S 0 = s := by
    funext kk
    simp only [S, Lag.outerStore, lagAccN, lagAccD, Nat.sub_zero]
    chain_at kk [(l .cnt), (l .c2), (l .an), (l .ad)]
  rw [start] at loop
  refine loop.congr ?_ rfl
  · funext kk
    simp only [S, Lag.outerStore]
    chain_at kk [(l .cnt), (l .c2), (l .an), (l .ad)]

/-! #### The preparation, the division and the cleanup -/

/-- The transitions of the preparation. -/
def lagSetupCost (k Wp : ℕ) : ℕ :=
  (2*Wp+2) + 1 + (3*Wp+2) + (3*(Wp-1)+2) + 1 + (2*k+2) + (2*Wp+2) + dblCost Wp

/-- The preparation: the width less one on `qw`, the accumulator at zero over one, the
copy of the count on `kn`, and the record width on the table's width stack. -/
def Lag.setup (l : Lag K) : Flow K :=
  .seq (copyAll (l .pw) (l .qw) (l .t1)) (.seq (drop (l .qw))
    (.seq (zeroWord (l .pw) (l .t2) (l .an)) (.seq (zeroWord (l .qw) (l .t2) (l .ad)) (.seq (put (l .ad) true)
    (.seq (copyAll (l .cnt) (l .kn) (l .t1))
    (.seq (copyAll (l .pw) (l .wid) (l .t1)) (dbl (l .wid) (l .kc) (l .t1))))))))

theorem Lag.setup_runs (l : Lag K) (hl : Function.Injective l) {Wp k : ℕ} (hWp : 1 ≤ Wp)
    {s : Store K} (hcnt : s (l .cnt) = unary k) (hpw : s (l .pw) = unary Wp)
    (hqw : s (l .qw) = []) (han : s (l .an) = []) (had : s (l .ad) = []) (hkn : s (l .kn) = [])
    (hwid : s (l .wid) = []) (hkc : s (l .kc) = []) (ht1 : s (l .t1) = []) (ht2 : s (l .t2) = []) :
    Runs (l.setup) s
      (s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ enc Wp 1][(l .kn) ↦ unary k]
        [(l .wid) ↦ unary (2*Wp)]) (lagSetupCost k Wp) := by
  have hne := Lag.ne_all hl
  have hu' := Lag.update_ne' hl
  have hne := Lag.ne_all hl
  have e : enc Wp 1 = true :: List.replicate (Wp-1) false := by
    rw [← Nat.sub_add_cancel hWp]
    exact enc_one _
  have e0 : enc Wp 0 = List.replicate Wp false := enc_zero Wp
  have eu : unary Wp = true :: unary (Wp-1) := by
    rw [← Nat.sub_add_cancel hWp]
    exact unary_succ _
  have c1 : Runs (copyAll (l .pw) (l .qw) (l .t1)) s (s[(l .qw) ↦ unary Wp]) (2*Wp+2) :=
    l.copyU_runs hl (A := .pw) (B := .qw) (T := .t1) (by decide) (by decide) (by decide)
      (n := Wp) hpw hqw ht1
  have c2 : Runs (drop (l .qw)) (s[(l .qw) ↦ unary Wp]) (s[(l .qw) ↦ unary (Wp-1)]) 1 :=
    (drop_runs (l .qw) _).congr (by funext k; chain_at k [(l .qw)]) rfl
  have c3 : Runs (zeroWord (l .pw) (l .t2) (l .an)) (s[(l .qw) ↦ unary (Wp-1)])
      (s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0]) (3*Wp+2) :=
    (zeroWord_runs (W := (l .pw)) (W' := (l .t2)) (A := (l .an)) (by lag_nodup) Wp
      (s := s[(l .qw) ↦ unary (Wp-1)]) (by simp [*]) (by simp [*])).congr
      (by funext k; chain_at k [(l .an)]) rfl
  have c4 : Runs (zeroWord (l .qw) (l .t2) (l .ad)) (s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0])
      (s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ List.replicate (Wp-1) false])
      (3*(Wp-1)+2) :=
    (zeroWord_runs (W := (l .qw)) (W' := (l .t2)) (A := (l .ad)) (by lag_nodup) (Wp-1)
      (s := s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0]) (by simp [*]) (by simp [*])).congr
      (by funext k; chain_at k [(l .ad)]) rfl
  have c5 : Runs (put (l .ad) true)
      (s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ List.replicate (Wp-1) false])
      (s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ enc Wp 1]) 1 :=
    (put_runs (l .ad) true _).congr (by funext k; chain_at k [(l .ad)]) rfl
  have c6 : Runs (copyAll (l .cnt) (l .kn) (l .t1))
      (s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ enc Wp 1])
      (s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ enc Wp 1][(l .kn) ↦ unary k]) (2*k+2) :=
    l.copyU_runs hl (A := .cnt) (B := .kn) (T := .t1) (by decide) (by decide) (by decide)
      (n := k) (s := s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ enc Wp 1])
      (by simp [*]) (by simp [*]) (by simp [*])
  have c7 : Runs (copyAll (l .pw) (l .wid) (l .t1))
      (s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ enc Wp 1][(l .kn) ↦ unary k])
      (s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ enc Wp 1][(l .kn) ↦ unary k]
        [(l .wid) ↦ unary Wp]) (2*Wp+2) :=
    l.copyU_runs hl (A := .pw) (B := .wid) (T := .t1) (by decide) (by decide) (by decide)
      (n := Wp)
      (s := s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ enc Wp 1][(l .kn) ↦ unary k])
      (by simp [*]) (by simp [*]) (by simp [*])
  have c8 := dbl_exact (P := (l .wid)) (D := (l .kc)) (T := (l .t1)) (by lag_nodup) (p := Wp)
    (s := s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ enc Wp 1][(l .kn) ↦ unary k]
      [(l .wid) ↦ unary Wp]) (by simp [*]) (by simp [*]) (by simp [*])
  have c8' : Runs (dbl (l .wid) (l .kc) (l .t1))
      (s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ enc Wp 1][(l .kn) ↦ unary k]
        [(l .wid) ↦ unary Wp])
      (s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ enc Wp 1][(l .kn) ↦ unary k]
        [(l .wid) ↦ unary (2*Wp)]) (dblCost Wp) :=
    c8.congr (by
      funext k
      chain_at k [(l .wid)]) rfl
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq c8'))))))).congr ?_
    (by unfold lagSetupCost; omega)
  funext k
  chain_at k [(l .qw), (l .an), (l .ad), (l .kn), (l .wid), (l .kc)]

/-- Drop the inputs of the stage and what it derived from them. -/
def Lag.cleanup (l : Lag K) : Flow K :=
  .seq (dropAll (l .cnt)) (.seq (dropAll (l .tab)) (.seq (dropAll (l .den)) (.seq (dropAll (l .pw))
    (.seq (dropAll (l .qw)) (.seq (dropAll (l .wid)) (dropAll (l .kn)))))))

/-- The transitions of the cleanup. -/
def lagCleanupCost (k Wp : ℕ) : ℕ :=
  (k+1) + (2*Wp*k+1) + (Wp+1) + (Wp+1) + (Wp-1+1) + (2*Wp+1) + (k+1)

theorem Lag.cleanup_runs (l : Lag K) (hl : Function.Injective l) {Wp k : ℕ} {t : ℕ → ℕ} {a : ℕ → ℤ}
    {c : ℤ} {s : Store K}
    (hcnt : s (l .cnt) = unary k) (htab : s (l .tab) = (lagRecords Wp t a k).flatten)
    (hden : s (l .den) = enc Wp c) (hpw : s (l .pw) = unary Wp) (hqw : s (l .qw) = unary (Wp-1))
    (hwid : s (l .wid) = unary (2*Wp)) (hkn : s (l .kn) = unary k) :
    Runs (l.cleanup) s
      (s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []][(l .pw) ↦ []][(l .qw) ↦ []][(l .wid) ↦ []]
        [(l .kn) ↦ []]) (lagCleanupCost k Wp) := by
  have hne := Lag.ne_all hl
  have eflat : ((lagRecords Wp t a k).map (fun r => r.length)).sum = 2 * Wp * k :=
    lagRecords_flat Wp t a k
  have c1 : Runs (dropAll (l .cnt)) s (s[(l .cnt) ↦ []]) (k+1) :=
    (dropAll_eq (A := (l .cnt)) (unary k) hcnt).congr rfl (by simp)
  have c2 : Runs (dropAll (l .tab)) (s[(l .cnt) ↦ []]) (s[(l .cnt) ↦ []][(l .tab) ↦ []])
      (2*Wp*k+1) := by
    refine (dropAll_eq (A := (l .tab)) ((lagRecords Wp t a k).flatten) (s := s[(l .cnt) ↦ []])
      (by simp [*])).congr rfl ?_
    rw [List.length_flatten]
    have e : List.map List.length (lagRecords Wp t a k) =
        (lagRecords Wp t a k).map (fun r => r.length) := rfl
    rw [e, eflat]
  have c3 : Runs (dropAll (l .den)) (s[(l .cnt) ↦ []][(l .tab) ↦ []])
      (s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []]) (Wp+1) :=
    (dropAll_eq (A := (l .den)) (enc Wp c) (s := s[(l .cnt) ↦ []][(l .tab) ↦ []]) (by simp [*])).congr
      rfl
      (by rw [enc_length])
  have c4 : Runs (dropAll (l .pw)) (s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []])
      (s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []][(l .pw) ↦ []]) (Wp+1) :=
    (dropAll_eq (A := (l .pw)) (unary Wp)
      (s := s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []]) (by simp [*])).congr rfl (by simp)
  have c5 : Runs (dropAll (l .qw)) (s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []][(l .pw) ↦ []])
      (s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []][(l .pw) ↦ []][(l .qw) ↦ []]) (Wp-1+1) :=
    (dropAll_eq (A := (l .qw)) (unary (Wp-1))
      (s := s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []][(l .pw) ↦ []]) (by simp [*])).congr rfl
      (by simp)
  have c6 : Runs (dropAll (l .wid))
      (s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []][(l .pw) ↦ []][(l .qw) ↦ []])
      (s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []][(l .pw) ↦ []][(l .qw) ↦ []][(l .wid) ↦ []])
      (2*Wp+1) :=
    (dropAll_eq (A := (l .wid)) (unary (2*Wp))
      (s := s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []][(l .pw) ↦ []][(l .qw) ↦ []])
      (by simp [*])).congr rfl (by simp)
  have c7 : Runs (dropAll (l .kn))
      (s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []][(l .pw) ↦ []][(l .qw) ↦ []][(l .wid) ↦ []])
      (s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []][(l .pw) ↦ []][(l .qw) ↦ []][(l .wid) ↦ []][(l .kn) ↦ []])
      (k+1) :=
    (dropAll_eq (A := (l .kn)) (unary k)
      (s := s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []][(l .pw) ↦ []][(l .qw) ↦ []][(l .wid) ↦ []])
      (by simp [*])).congr rfl (by simp)
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq c7)))))).congr
    (by funext k; chain_at k [(l .cnt), (l .tab), (l .den), (l .pw), (l .qw), (l .wid), (l .kn)])
    (by unfold lagCleanupCost; omega)

/-- A bound on the exact division of the accumulated pair at width `Wp`. -/
def lagDivCost (Wp : ℕ) : ℕ := 15*(Wp+2) + Div.ticks Wp Wp

/-- The unit's exact division of a pair at width `Wp`: the quotient of the numerator by
the denominator, at the exact cost of the division of their signs. -/
theorem Lag.divUnit (l : Lag K) (hl : Function.Injective l) {Wp : ℕ} (hWp : 1 ≤ Wp) (x y : ℤ)
    (hy : y ≠ 0) (hd : y ∣ x) (hxo : |x| < 2^(Wp-1)) (hyo : |y| < 2^(Wp-1)) :
    Arith.UnitBin l.u Wp x y (fun x y => x / y) (Arith.divFlow l.u)
      (Routines.divCost (Wp-1) (decide (x < 0)) (decide (y < 0))) := by
  have hWp' : Wp - 1 + 1 = Wp := Nat.sub_add_cancel hWp
  intro s hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
  have r := divFlow_runs l.u (l.u_nodup hl) (Wp-1) x y (x / y) (Int.ediv_mul_cancel hd).symm hy
    (abs_lt.mp hxo).1.le (abs_lt.mp hxo).2 (abs_lt.mp hyo).1.le (abs_lt.mp hyo).2
    (by rw [hWp']; exact h1) (by rw [hWp']; exact h2) h3 h4 h5 h6 h7
  rw [hWp'] at r
  exact r

/-- The exact cost of the division is below the bound at the width. -/
theorem lagDivCost_le {Wp : ℕ} (hWp : 1 ≤ Wp) (sx sy : Bool) :
    Routines.divCost (Wp-1) sx sy ≤ lagDivCost Wp := by
  unfold Routines.divCost lagDivCost
  rw [Nat.sub_add_cancel hWp]
  split <;> split <;> omega

/-- Divide the accumulated pair, keep the low `w` bits of the quotient on `out`, and drop
the rest, the inputs and what the preparation derived from them: the stage leaves every
one of its stacks empty. -/
def Lag.finish (l : Lag K) (wd out : K) : Flow K :=
  .seq (Arith.binInto l.u (l .an) (l .ad) (l .q) (l .t1) (Arith.divFlow l.u))
    (.seq (Grid.popWord wd (l .t2) (l .q) (l .vo) (l .t1)) (.seq (moveWord (l .vo) out (l .t1))
    (.seq (dropAll (l .q)) (l.cleanup))))

/-- The transitions of the division, the narrowing and the cleanup. -/
def lagFinishCost (k Wp w : ℕ) : ℕ :=
  (6*Wp+6+lagDivCost Wp) + (4*w+3) + (2*w+2) + (Wp-w+1) + lagCleanupCost k Wp

/-- Only the two sign passes depend on the values in the final pair. -/
def finishTicks (k Wp w : ℕ) (sx sy : Bool) : ℕ :=
  (6*Wp+6+Routines.divCost (Wp-1) sx sy) + (4*w+3) + (2*w+2) + (Wp-w+1) +
    lagCleanupCost k Wp

theorem Lag.finish_runs (l : Lag K) (hl : Function.Injective l) {Wp k w : ℕ} (hWp : 1 ≤ Wp)
    (hw : w ≤ Wp) {t : ℕ → ℕ} {a : ℕ → ℤ} {c N D v : ℤ}
    (hv : ((N : ℚ)) / ((D : ℚ)) = ((v : ℤ) : ℚ)) (hD : D ≠ 0) (hv0 : 0 ≤ v) (hvw : v < 2^w)
    (hNo : |N| < 2^(Wp-1)) (hDo : |D| < 2^(Wp-1))
    {s : Store K} {wd out : K} (hwd : ∀ x, l x ≠ wd) (hout : ∀ x, l x ≠ out)
    (han : s (l .an) = enc Wp N) (had : s (l .ad) = enc Wp D) (hu : l.u.Clear s)
    (hq : s (l .q) = []) (hvo : s (l .vo) = []) (ht1 : s (l .t1) = []) (ht2 : s (l .t2) = [])
    (hwd' : s wd = unary w) (hout' : s out = [])
    (hcnt : s (l .cnt) = unary k) (htab : s (l .tab) = (lagRecords Wp t a k).flatten)
    (hden : s (l .den) = enc Wp c) (hpw : s (l .pw) = unary Wp) (hqw : s (l .qw) = unary (Wp-1))
    (hwid : s (l .wid) = unary (2*Wp)) (hkn : s (l .kn) = unary k) :
    Runs (l.finish wd out) s
      (s[(l .an) ↦ []][(l .ad) ↦ []][(l .q) ↦ []][(l .vo) ↦ []][out ↦ enc w v]
        [(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []][(l .pw) ↦ []][(l .qw) ↦ []][(l .wid) ↦ []]
        [(l .kn) ↦ []]) (finishTicks k Wp w (decide (N < 0)) (decide (D < 0))) := by
  have hu' := Lag.update_ne' hl
  have hne := Lag.ne_all hl
  have hnd : [wd, (l .t2), (l .q), (l .vo), (l .t1)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or, or_false,
      and_true, not_false_eq_true]
    repeat' constructor
    all_goals first
      | exact fun e => hwd _ e.symm
      | exact l.ne hl (by decide)
  have hnd2 : [(l .vo), out, (l .t1)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or, or_false,
      and_true, not_false_eq_true]
    repeat' constructor
    all_goals first
      | exact fun e => hout _ e.symm
      | exact fun e => hout _ e
      | exact l.ne hl (by decide)
  have hvN : N = v * D := by
    have h : ((N : ℚ)) = ((v : ℤ) : ℚ) * (D : ℚ) := (div_eq_iff (by exact_mod_cast hD)).mp hv
    exact_mod_cast h
  have hvD : D ∣ N := ⟨v, hvN.trans (mul_comm v D)⟩
  have hvD' : N / D = v := mul_right_cancel₀ hD (by rw [Int.ediv_mul_cancel hvD, hvN])
  have c1 : Runs (Arith.binInto l.u (l .an) (l .ad) (l .q) (l .t1) (Arith.divFlow l.u)) s
      (s[(l .an) ↦ []][(l .ad) ↦ []][(l .q) ↦ enc Wp v])
      (Routines.divCost (Wp-1) (decide (N < 0)) (decide (D < 0)) + 3*(2*Wp+2)) := by
    have c1' := binInto_runs l.u (A := (l .an)) (B := (l .ad)) (C := (l .q)) (T := (l .t1)) (by lag_nodup)
      Wp N D (fun x y => x / y) _ han had hu ht1
      (l.divUnit hl hWp N D hD hvD hNo hDo)
    refine c1'.congr ?_ rfl
    funext k
    simp only [hvD']
    chain_at k [(l .q)]
  have c2 : Runs (Grid.popWord wd (l .t2) (l .q) (l .vo) (l .t1)) (s[(l .an) ↦ []][(l .ad) ↦ []][(l .q) ↦ enc Wp v])
      (s[(l .an) ↦ []][(l .ad) ↦ []][(l .q) ↦ (enc Wp v).drop w][(l .vo) ↦ enc w v]) (4*w+3) := by
    refine (popWord_runs hnd ((enc Wp v).take w) ((enc Wp v).drop w)
      (s := s[(l .an) ↦ []][(l .ad) ↦ []][(l .q) ↦ enc Wp v]) (by rw [List.take_append_drop]; simp)
      (by
        rw [upd_ext _ _ (hwd Reg.q), upd_ext _ _ (hwd Reg.ad), upd_ext _ _ (hwd Reg.an), hwd',
          List.length_take, enc_length, Nat.min_eq_left hw]) (by simp [*]) (by simp [*])).congr ?_ ?_
    · funext k
      have et : (enc Wp v).take w = enc w v := enc_take hw hv0 hvw
      simp only [et]
      chain_at k [(l .q), (l .vo)]
    · rw [List.length_take, enc_length, Nat.min_eq_left hw]
  have hvo' : out ≠ (l .vo) := fun e => hout _ e.symm
  have hq' : out ≠ (l .q) := fun e => hout _ e.symm
  have c3 : Runs (moveWord (l .vo) out (l .t1))
      (s[(l .an) ↦ []][(l .ad) ↦ []][(l .q) ↦ (enc Wp v).drop w][(l .vo) ↦ enc w v])
      (s[(l .an) ↦ []][(l .ad) ↦ []][(l .q) ↦ (enc Wp v).drop w][(l .vo) ↦ []][out ↦ enc w v]) (2*w+2) := by
    refine (moveWord_runs (A := (l .vo)) (B := out) (T := (l .t1)) hnd2 (enc w v)
      (s := s[(l .an) ↦ []][(l .ad) ↦ []][(l .q) ↦ (enc Wp v).drop w][(l .vo) ↦ enc w v])
      (by simp) (by simp [*])).congr ?_ (by rw [enc_length])
    funext k
    chain_at k [(l .vo), out]
  have c4 : Runs (dropAll (l .q))
      (s[(l .an) ↦ []][(l .ad) ↦ []][(l .q) ↦ (enc Wp v).drop w][(l .vo) ↦ []][out ↦ enc w v])
      (s[(l .an) ↦ []][(l .ad) ↦ []][(l .q) ↦ []][(l .vo) ↦ []][out ↦ enc w v]) (Wp-w+1) := by
    refine (dropAll_eq (A := (l .q)) ((enc Wp v).drop w)
      (s := s[(l .an) ↦ []][(l .ad) ↦ []][(l .q) ↦ (enc Wp v).drop w][(l .vo) ↦ []][out ↦ enc w v])
      (by simp [*])).congr (by
        funext k
        chain_at k [(l .q)]) ?_
    rw [List.length_drop, enc_length]
  have c5 := l.cleanup_runs hl (Wp := Wp) (k := k) (t := t) (a := a) (c := c)
    (s := s[(l .an) ↦ []][(l .ad) ↦ []][(l .q) ↦ []][(l .vo) ↦ []][out ↦ enc w v])
    (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
  exact (c1.seq (c2.seq (c3.seq (c4.seq c5)))).congr rfl (by unfold finishTicks; omega)

/-! #### The stage -/

/-- The transitions of the Lagrange stage. -/
def lagrangeCost (k Wp w : ℕ) : ℕ :=
  lagSetupCost k Wp + lagOuterLoopCost k Wp + lagFinishCost k Wp w

/-- Exact transitions, from the first width copy through the last
cleanup test. The loop counts are independent of the sample values. -/
def lagrangeTicks (k Wp w : ℕ) (sx sy : Bool) : ℕ :=
  lagSetupCost k Wp + (outerTicks k Wp + finishTicks k Wp w sx sy)

theorem innerStepTicks_le (Wp i : ℕ) {j k : ℕ} (hj : j < k) :
    innerStepTicks Wp i j ≤ lagInnerCost k Wp := by
  have cmp : min (i+1) (j+1) ≤ k := (min_le_right _ _).trans hj
  unfold innerStepTicks lagInnerCost
  split
  · have big : k ≤ k * (2*(2*Wp)+3) := Nat.le_mul_of_pos_right k (by omega)
    unfold readPointCost Records.readCost
    omega
  · have read := readCost_mono (W := 2*Wp) hj.le
    unfold readPointCost
    omega

theorem outerTicks_le (k Wp : ℕ) : outerTicks k Wp ≤ lagOuterLoopCost k Wp := by
  have inner (i : ℕ) : innerTicks k Wp i ≤ lagInnerLoopCost k Wp := by
    have h : (∑ j ∈ Finset.range k, (innerStepTicks Wp i j + 1)) ≤
        ∑ _j ∈ Finset.range k, (lagInnerCost k Wp + 1) :=
      Finset.sum_le_sum fun _ hj =>
        Nat.add_le_add_right (innerStepTicks_le Wp i (Finset.mem_range.mp hj)) 1
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
    exact Nat.add_le_add_right (Nat.add_le_add_right h _) _
  have h : (∑ i ∈ Finset.range k, (outerStepTicks k Wp i + 1)) ≤
      ∑ _i ∈ Finset.range k, (lagOuterCost k Wp + 1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have lt := Finset.mem_range.mp hi
    have read := readCost_mono (W := 2*Wp) lt.le
    have loop := inner i
    unfold outerStepTicks lagOuterCost readRecordCost
    omega
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  exact Nat.add_le_add_right (Nat.add_le_add_right h _) _

theorem lagrangeTicks_le (k Wp w : ℕ) (sx sy : Bool) (hp : 1 ≤ Wp) :
    lagrangeTicks k Wp w sx sy ≤ lagrangeCost k Wp w := by
  have div := lagDivCost_le hp sx sy
  have loop := outerTicks_le k Wp
  unfold lagrangeTicks lagrangeCost finishTicks lagFinishCost
  omega

/-- The Lagrange stage. -/
def lagrangeFlow (l : Lag K) (wd out : K) : Flow K :=
  .seq (l.setup) (.seq (l.outer) (l.finish wd out))

/-- The Lagrange stage from the pairs: the count of the pairs, their records, the common
denominator and the width of the pairs on their stacks, every other stack of the stage
empty, the bit length on `wd` and `out` empty. It leaves the word of the value of the
accumulated pair on `out`, every stack of the stage empty, and changes no other stack. -/
theorem lagrangeFlow_exact (l : Lag K) (hl : Function.Injective l) {Wp k w : ℕ} (hWp : 1 ≤ Wp)
    (hw : w ≤ Wp) {t : ℕ → ℕ} {a : ℕ → ℤ} {c v : ℤ}
    (hv : ((lagAccN t a c k k : ℚ)) / ((lagAccD t a c k k : ℚ)) = ((v : ℤ) : ℚ))
    (hD : lagAccD t a c k k ≠ 0) (hv0 : 0 ≤ v) (hvw : v < 2^w)
    (hNo : |lagAccN t a c k k| < 2^(Wp-1)) (hDo : |lagAccD t a c k k| < 2^(Wp-1))
    {s : Store K} {wd out : K} (hwd : ∀ x, l x ≠ wd) (hout : ∀ x, l x ≠ out)
    (hcnt : s (l .cnt) = unary k) (htab : s (l .tab) = (lagRecords Wp t a k).flatten)
    (hden : s (l .den) = enc Wp c) (hpw : s (l .pw) = unary Wp)
    (hempty : ∀ x : Reg, x ∉ Reg.input → s (l x) = [])
    (hwd' : s wd = unary w) (hout' : s out = []) :
    Runs (lagrangeFlow l wd out) s
      (s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []][(l .pw) ↦ []][out ↦ enc w v])
        (lagrangeTicks k Wp w (decide (lagAccN t a c k k < 0)) (decide (lagAccD t a c k k < 0))) := by
  have hu' := Lag.update_ne' hl
  have hne := Lag.ne_all hl
  have he : ∀ x : Reg, x ∉ [Reg.cnt, Reg.tab, Reg.den, Reg.pw] → s (l x) = [] := hempty
  have hu : l.u.Clear s := by
    intro A hA
    rw [Lag.list_u] at hA
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
    exact he x (Reg.not_mem_input_of_mem_unit hx)
  have htc : l.TClear s := ⟨he _ Reg.not_mem_input_tcnt, he _ Reg.not_mem_input_buf,
    he _ Reg.not_mem_input_tmp⟩
  have c0 := l.setup_runs hl (Wp := Wp) (k := k) hWp hcnt hpw (he _ (by decide)) (he _ (by decide)) (he _ (by decide))
    (he _ (by decide)) (he _ (by decide)) (he _ (by decide)) (he _ (by decide)) (he _ (by decide))
  have c1 := l.outer_runs hl hWp (Wp := Wp) (k := k) (t := t) (a := a) (c := c)
    (s := s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ enc Wp 1][(l .kn) ↦ unary k]
      [(l .wid) ↦ unary (2*Wp)])
    (hcnt := by simp [*]) (hc2 := by simp [*]) (hkn := by simp [*]) (hkc := by simp [*])
    (hqw := by simp [*]) (hden := by simp [*]) (hx := by simp [*]) (hW := by simp [*])
    (hpw := by simp [*]) (htab := by simp [*]) (hio := by simp [*])
    (htc := (((((htc.upd hl (x := Reg.qw) (by decide)).upd hl (x := Reg.an) (by decide)).upd hl (x := Reg.ad) (by decide)).upd hl (x := Reg.kn) (by decide)).upd hl (x := Reg.wid) (by decide)))
    (ht1 := by simp [*]) (ht2 := by simp [*]) (han := by simp [*]) (had := by simp [*])
    (hpt := by simp [*]) (hbn := by simp [*]) (hpj := by simp [*]) (hpc := by simp [*])
    (hcd := by simp [*]) (hwn := by simp [*]) (hwd := by simp [*]) (htn := by simp [*])
    (htd := by simp [*]) (hon := by simp [*]) (hod := by simp [*]) (hxx := by simp [*])
    (hcx := by simp [*]) (hcxd := by simp [*]) (hne := by simp [*])
    (hu := (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl hu (x := Reg.qw) (by decide)) (x := Reg.an) (by decide)) (x := Reg.ad) (by decide)) (x := Reg.kn) (by decide)) (x := Reg.wid) (by decide)))
  have c2 := l.finish_runs hl hWp hw (Wp := Wp) (k := k) (t := t) (a := a) (c := c) (N := lagAccN t a c k k)
    (D := lagAccD t a c k k) (v := v) hv hD hv0 hvw hNo hDo hwd hout
    (s := s[(l .qw) ↦ unary (Wp-1)][(l .an) ↦ enc Wp 0][(l .ad) ↦ enc Wp 1][(l .kn) ↦ unary k]
      [(l .wid) ↦ unary (2*Wp)][(l .an) ↦ enc Wp (lagAccN t a c k k)]
      [(l .ad) ↦ enc Wp (lagAccD t a c k k)])
    (han := by simp [*])
    (had := by simp [*])
    (hu := (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl (Lag.Clear.upd hl
      (Lag.Clear.upd hl (Lag.Clear.upd hl hu (x := Reg.qw) (by decide)) (x := Reg.an) (by decide))
      (x := Reg.ad) (by decide)) (x := Reg.kn) (by decide)) (x := Reg.wid) (by decide)) (x := Reg.an) (by decide))
      (x := Reg.ad) (by decide)))
    (hq := by simp [*]) (hvo := by simp [*]) (ht1 := by simp [*]) (ht2 := by simp [*])
    (hwd' := by rw [upd_ext _ _ (hwd Reg.ad), upd_ext _ _ (hwd Reg.an), upd_ext _ _ (hwd Reg.wid),
      upd_ext _ _ (hwd Reg.kn), upd_ext _ _ (hwd Reg.ad), upd_ext _ _ (hwd Reg.an),
      upd_ext _ _ (hwd Reg.qw), hwd'])
    (hout' := by rw [upd_ext _ _ (hout Reg.ad), upd_ext _ _ (hout Reg.an), upd_ext _ _ (hout Reg.wid),
      upd_ext _ _ (hout Reg.kn), upd_ext _ _ (hout Reg.ad), upd_ext _ _ (hout Reg.an),
      upd_ext _ _ (hout Reg.qw), hout'])
    (hcnt := by simp [*]) (htab := by simp [*])
    (hden := by simp [*]) (hpw := by simp [*]) (hqw := by simp [*]) (hwid := by simp [*])
    (hkn := by simp [*])
  have hout' : ∀ x : Reg, out ≠ (l x) := fun x e => hout x e.symm
  refine (c0.seq (c1.seq c2)).congr ?_ rfl
  funext k
  chain_at k [(l .qw), (l .an), (l .ad), (l .kn), (l .wid), (l .cnt), (l .tab), (l .den), (l .pw), out,
    (l .q), (l .vo)]

/-- The previous uniform interface follows by forgetting the exact clock. -/
theorem lagrangeFlow_runs (l : Lag K) (hl : Function.Injective l) {Wp k w : ℕ} (hWp : 1 ≤ Wp)
    (hw : w ≤ Wp) {t : ℕ → ℕ} {a : ℕ → ℤ} {c v : ℤ}
    (hv : ((lagAccN t a c k k : ℚ)) / ((lagAccD t a c k k : ℚ)) = ((v : ℤ) : ℚ))
    (hD : lagAccD t a c k k ≠ 0) (hv0 : 0 ≤ v) (hvw : v < 2^w)
    (hNo : |lagAccN t a c k k| < 2^(Wp-1)) (hDo : |lagAccD t a c k k| < 2^(Wp-1))
    {s : Store K} {wd out : K} (hwd : ∀ x, l x ≠ wd) (hout : ∀ x, l x ≠ out)
    (hcnt : s (l .cnt) = unary k) (htab : s (l .tab) = (lagRecords Wp t a k).flatten)
    (hden : s (l .den) = enc Wp c) (hpw : s (l .pw) = unary Wp)
    (hempty : ∀ x : Reg, x ∉ Reg.input → s (l x) = [])
    (hwd' : s wd = unary w) (hout' : s out = []) :
    RunsLE (lagrangeFlow l wd out) s
      (s[(l .cnt) ↦ []][(l .tab) ↦ []][(l .den) ↦ []][(l .pw) ↦ []][out ↦ enc w v]) (lagrangeCost k Wp w) :=
  (lagrangeFlow_exact l hl hWp hw hv hD hv0 hvw hNo hDo hwd hout hcnt htab hden hpw
    hempty hwd' hout').le (lagrangeTicks_le _ _ _ _ _ hWp)

end Flows

end HasseCounting.Stack.Lagrange
