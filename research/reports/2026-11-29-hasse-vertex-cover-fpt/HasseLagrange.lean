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


/-! ### The stacks and the flows -/

section Flows

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- The record table of the pairs: record `i` holds the point `t i` and the numerator
`a i`, the point on top when the record is read. -/
def lagRecords (Wp : ℕ) (t : ℕ → ℕ) (a : ℕ → ℤ) (k : ℕ) : List (List Bool) :=
  (List.range k).map fun i => enc Wp ((t i : ℤ)) ++ enc Wp (a i)

theorem lagRecords_length (Wp : ℕ) (t : ℕ → ℕ) (a : ℕ → ℤ) (k i : ℕ) (hi : i < k) :
    (lagRecords Wp t a k)[i] = enc Wp ((t i : ℤ)) ++ enc Wp (a i) := by
  simp [lagRecords, hi]

theorem lagRecords_width (Wp : ℕ) (t : ℕ → ℕ) (a : ℕ → ℤ) (k : ℕ) :
    ∀ r ∈ lagRecords Wp t a k, r.length = 2 * Wp := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  rw [List.length_append, enc_length, enc_length]

theorem lagRecords_flat (Wp : ℕ) (t : ℕ → ℕ) (a : ℕ → ℤ) (k : ℕ) :
    ((lagRecords Wp t a k).map (fun r => r.length)).sum = 2 * Wp * k := by
  classical
  rw [lagRecords, List.map_map]
  refine (List.sum_eq_card_nsmul _).trans ?_
  · simp
  · intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    rw [List.length_append, enc_length, enc_length]

/-- The stacks of the Lagrange stage. The unit, the record table of the pairs, the
number of retained points with its two loop registers, the common denominator, the
width of the pairs with its predecessor, the two indices of the loops, the point read
in the outer pass and the point and numerator read in the inner pass, a copy of the
outer point, the outer numerator and a copy of the denominator, the weight pair, the
output pair of the inner product, the term pair, the accumulator pair, the saved word
of a pair addition, the three stacks of the comparison, the quotient before the
narrowing with its loop register, and the two scratch stacks of the moves. -/
structure Lag (K : Type) where
  u : Arith.Wiring K
  tb : Arith.Table K
  cnt : K
  c2 : K
  kc : K
  k2 : K
  den : K
  pw : K
  qw : K
  ix : K
  jx : K
  pt : K
  pj : K
  pc : K
  jk : K
  bn : K
  cd : K
  wn : K
  wd : K
  on : K
  od : K
  tn : K
  td : K
  an : K
  ad : K
  xx : K
  cx : K
  cxd : K
  ne : K
  q : K
  w2 : K
  t1 : K
  t2 : K

/-- Every stack of the stage. -/
def Lag.stacks (l : Lag K) : List K :=
  [l.u.lhs, l.u.rhs, l.u.out, l.u.factor, l.u.saved, l.u.result, l.u.quo,
    l.tb.tab, l.tb.idx, l.tb.wid, l.tb.cnt, l.tb.buf, l.tb.tmp, l.tb.io,
    l.cnt, l.c2, l.kc, l.k2, l.den, l.pw, l.qw, l.ix, l.jx, l.pt, l.pj, l.pc, l.jk, l.bn,
    l.cd, l.wn, l.wd, l.on, l.od, l.tn, l.td, l.an, l.ad, l.xx, l.cx, l.cxd, l.ne, l.q,
    l.w2, l.t1, l.t2]

theorem Lag.stacks_nodup {l : Lag K} (h : l.stacks.Nodup) : l.u.list.Nodup ∧ l.tb.list.Nodup ∧
    ∀ A ∈ l.stacks, A ∉ l.u.list ++ l.tb.list → True := by
  refine ⟨?_, ?_, fun A _ _ => trivial⟩
  · have h' := h
    simp only [Lag.stacks] at h'
    nodup_ne h'
    nodup_intro
  · have h' := h
    simp only [Lag.stacks] at h'
    nodup_ne h'
    nodup_intro

/-- The accumulator pair. -/
def Lag.acc (l : Lag K) : Arith.Pair K := ⟨l.an, l.ad⟩
/-- The weight pair. -/
def Lag.wt (l : Lag K) : Arith.Pair K := ⟨l.wn, l.wd⟩
/-- The output pair of the inner product. -/
def Lag.out (l : Lag K) : Arith.Pair K := ⟨l.on, l.od⟩
/-- The term pair. -/
def Lag.term (l : Lag K) : Arith.Pair K := ⟨l.tn, l.td⟩
/-- The pair of the outer numerator and the common denominator. -/
def Lag.left (l : Lag K) : Arith.Pair K := ⟨l.bn, l.cd⟩
/-- The pair of the inner point and the difference. -/
def Lag.factor (l : Lag K) : Arith.Pair K := ⟨l.tn, l.td⟩

/-- Read the record on top of the table's input-output stack: its point onto `P` and its
numerator onto `N`, through the empty `t1`, counting the bits on `t2`. -/
def Lag.readInto (l : Lag K) (P N : K) : Flow K :=
  .seq (Grid.popWord l.pw l.t2 l.tb.io P l.t1) (Grid.popWord l.pw l.t2 l.tb.io N l.t1)

/-- One pass of the inner loop: read the record of the pass, and unless it is the record
of the outer pass, multiply the weight pair by the point and its difference to the outer
point. The index is increased either way. -/
def Lag.innerStep (l : Lag K) : Flow K :=
  .seq (copyAll l.jx l.tb.idx l.t1) (.seq (Arith.readFlow l.tb)
    (.seq (l.readInto l.pj l.jk) (dropAll l.jk)))
    (.seq (cmpFlow l.ix l.jx l.cx l.cxd l.ne (fun o => o != .eq))
    (.seq (Odometer.guard l.ne
      (.seq (copyWord l.pj l.tn l.t1 l.t2) (.seq (copyWord l.pt l.pc l.t1 l.t2)
      (.seq (Arith.subInto l.u l.pj l.pc l.td l.t1)
      (.seq (Arith.pairMul l.u l.wt l.factor l.out l.t1)
      (.seq (Arith.pairMove l.out l.wt l.t1) (dropAll l.pc)))))))
      (put l.jx true)))

/-- The inner loop: one pass per retained point, over a copy of their number. -/
def Lag.inner (l : Lag K) : Flow K :=
  .seq (copyAll l.cnt l.kc l.t1) (.seq (times l.kc l.k2 (l.innerStep))
    (.seq (dropAll l.kc) (dropAll l.jx)))

/-- One pass of the outer loop: read the record of the pass, start the weight pair at
one, run the inner loop, multiply the value by the weight and add the term to the
accumulator. The index is increased. -/
def Lag.outerStep (l : Lag K) : Flow K :=
  .seq (copyAll l.ix l.tb.idx l.t1) (.seq (Arith.readFlow l.tb)
    (.seq (l.readInto l.pt l.bn)
    (.seq (zeroWord l.qw l.t2 l.wn) (.seq (put l.wn true)
    (.seq (zeroWord l.qw l.t2 l.wd) (.seq (put l.wd true)
    (.seq (l.inner)
    (.seq (copyWord l.den l.cd l.t1 l.t2)
    (.seq (Arith.pairMul l.u l.left l.wt l.term l.t1)
    (.seq (Arith.pairAdd l.u l.acc l.term l.out l.xx l.t1 l.t2)
    (.seq (Arith.pairMove l.out l.acc l.t1)
    (.seq (dropAll l.pt) (put l.ix true))))))))))))))

/-- The outer loop: one pass per retained point. -/
def Lag.outer (l : Lag K) : Flow K := times l.cnt l.c2 (l.outerStep l)

/-- The preparation: the width less one on `qw`, the accumulator at zero over one, and
the record width on the table's width stack. -/
def Lag.setup (l : Lag K) : Flow K :=
  .seq (copyAll l.pw l.qw l.t1) (.seq (drop l.qw)
    (.seq (zeroWord l.pw l.t2 l.an) (.seq (zeroWord l.qw l.t2 l.ad) (.seq (put l.ad true)
    (.seq (copyAll l.pw l.tb.wid l.t1) (Layout.dbl l.tb.wid l.kc l.t1))))))

/-- Drop the inputs of the stage and what it derived from them. -/
def Lag.cleanup (l : Lag K) : Flow K :=
  .seq (dropAll l.cnt) (.seq (dropAll l.tb.tab) (.seq (dropAll l.den) (.seq (dropAll l.pw)
    (.seq (dropAll l.qw) (.seq (dropAll l.tb.wid) (dropAll l.ix))))))

/-- Divide the accumulated pair exactly on the unit, keep the low `w` bits of the
quotient, the bit length `w` lying on `wd`, and drop the inputs. -/
def Lag.finish (l : Lag K) (wd out : K) : Flow K :=
  .seq (Arith.binInto l.u l.an l.ad l.q l.t1 (Arith.divFlow l.u))
    (.seq (Grid.popWord wd l.w2 l.q out l.t2) (.seq (dropAll l.q) (l.cleanup)))

/-- The Lagrange stage. -/
def lagrangeFlow (l : Lag K) (wd out : K) : Flow K :=
  .seq (l.setup) (.seq (l.outer) (l.finish l wd out))

/-! ### The costs -/

open Arith Routines Records Grid Layout

/-- The transitions of a pass of the inner loop at the pair width `Wp`, with at most `k`
records. -/
def lagInnerCost (k Wp : ℕ) : ℕ :=
  (2*k+2) + Records.readCost k (2*Wp) + (4*Wp+3) + (4*Wp+3) + (Wp+1) + (3*k+3) + 1 +
    (3*Wp+3) + (3*Wp+3) + (8*Wp+8) + pairMulCost Wp + (4*Wp+4) + (Wp+1) + 1

/-- The transitions of the inner loop. -/
def lagInnerLoopCost (k Wp : ℕ) : ℕ :=
  (2*k+2) + (k*(lagInnerCost k Wp+1)+k+2) + (k+1) + (k+1)

/-- The transitions of a pass of the outer loop. -/
def lagOuterCost (k Wp : ℕ) : ℕ :=
  (2*k+2) + Records.readCost k (2*Wp) + (4*Wp+3) + (4*Wp+3) + (3*Wp+3) + (3*Wp+3) +
    lagInnerLoopCost k Wp + (3*Wp+3) + pairMulCost Wp + pairAddCost Wp + (4*Wp+4) + (Wp+1) + 1

/-- A bound on the exact division of the accumulated pair. -/
def lagDivCost (Wp : ℕ) : ℕ := 15*(Wp+1) + Div.ticks Wp Wp

/-- The transitions of the preparation. -/
def lagSetupCost (Wp : ℕ) : ℕ := 15*Wp+12

/-- The transitions of the division, the narrowing and the cleanup. -/
def lagFinishCost (k Wp w : ℕ) : ℕ :=
  (8*Wp+8+lagDivCost Wp) + (4*w+3) + (Wp+1) + (k+1) + (2*Wp*k+1) + (Wp+1) + (Wp+1) +
    (2*Wp+1) + (k+1)

/-- A bound on the transitions of the Lagrange stage. -/
def lagrangeCost (k Wp w : ℕ) : ℕ :=
  lagSetupCost Wp + (k*(lagOuterCost k Wp+1)+k+2) + lagFinishCost k Wp w

end Flows

end HasseCounting.Stack.Lagrange
