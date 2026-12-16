import MathProofs.ATSPCore.Enumeration
import Mathlib.Analysis.Real.Sqrt

/-! Leading estimate of the three more restrictive cores: the zero table,
the rectangular table and the one-sided table. A layer chooses `d` exits and
`d` suffix labels from the `m` outside labels and `s` singleton core labels
from the `p` core labels, and every exit contributes the square `z^2`, with
`z = 1`, `z^2 = ab` or `z = a`. The layers with at most `m` exits and
singleton labels together are at most `(2t+z)^(2m)(1+4/t^2)^p` for every
`t ≥ 1`. At 90% core the bases of `z = 1, 2, 8` with `t = 6, 6, 29/4` are
below `1.84`, `1.87` and `1.992` before the recursion overhead. The
rectangular table enters through `√(ab)`, bounded by any rational above it. -/
noncomputable section
namespace ATSPCore
open Finset
open scoped Classical

variable {p m d s : ℕ}

section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- One layer of a restricted optimization. -/
def special (z : K) (p m d s : ℕ) : K :=
  (m.choose d : K)^2 * (p.choose s : K) * z^(2*d) * 4^(m+s-d)

/-- All layers with at most `m` exits and singleton labels. -/
def specialSum (z : K) (p m : ℕ) : K :=
  ∑ d ∈ range (m+1), ∑ s ∈ range (m+1-d), special z p m d s

/-- The layers grow with `z^2`. -/
lemma specialSum_mono {z z' : K} (h : z^2 ≤ z'^2) (p m : ℕ) :
    specialSum z p m ≤ specialSum z' p m := by
  have hpow : ∀ d, z^(2*d) ≤ z'^(2*d) := fun d => by
    rw [pow_mul z 2 d, pow_mul z' 2 d]
    exact pow_le_pow_left₀ (show 0 ≤ z^2 by positivity) h d
  unfold specialSum special
  apply sum_le_sum
  intro d _
  apply sum_le_sum
  intro s _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow d) (by positivity))
    (by positivity)

/-- A sum of nonnegative terms that vanish above `n` grows to `n+1` terms. -/
lemma sum_extend {k n : ℕ} {g : ℕ → K} (hg : ∀ j, 0 ≤ g j)
    (hz : ∀ j, n < j → g j = 0) :
    ∑ j ∈ range k, g j ≤ ∑ j ∈ range (n+1), g j := by
  rcases le_or_gt k (n+1) with h | h
  · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr h) fun j _ _ => hg j
  · rw [sum_subset (range_subset_range.mpr h.le) fun j hj hj' => hz j (by
      simp only [Finset.mem_range, not_lt] at hj'; omega)]

/-- The square of a sum of nonnegative terms dominates the sum of squares. -/
lemma sq_sum_le {u : ℕ → K} {n : ℕ} (hu : ∀ d, 0 ≤ u d) :
    ∑ d ∈ range (n+1), u d ^ 2 ≤ (∑ d ∈ range (n+1), u d) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  apply sum_le_sum
  intro d hd
  refine le_trans ?_ (single_le_sum (f := fun e => u d * u e)
    (fun e _ => mul_nonneg (hu d) (hu e)) hd)
  rw [sq]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The binomial theorem with the powers on one side. -/
lemma choose_sum_pow (n : ℕ) (x : K) :
    (∑ j ∈ range (n+1), (n.choose j : K) * x^j) = (1+x)^n := by
  rw [show (1+x)^n = (x+1)^n by rw [add_comm 1 x], add_pow]
  simp only [one_pow, mul_one]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The exit part of one layer: every exit brings `z^2` and the four letters
of its path, and the tilt `t^2` moves from the outside labels. -/
lemma exit_part {z t : K} (ht : t ≠ 0) (hd : d ≤ m) :
    (m.choose d : K)^2 * z^(2*d) * 4^(m-d) * t^(2*(m-d)) =
      (4^m * t^(2*m)) * ((m.choose d : K) * (z/(2*t))^d)^2 := by
  have h4 : (2:K)^(2*d) = 4^d := by rw [pow_mul]; norm_num
  have h2 : ((z/(2*t))^d)^2 = z^(2*d) / (4^d * t^(2*d)) := by
    rw [show ((z/(2*t))^d)^2 = (z/(2*t))^(2*d) from (pow_mul _ d 2).symm.trans
      (by congr 1; ring), div_pow, mul_pow, h4]
  have e4 : (4:K)^m = 4^(m-d) * 4^d := by rw [← pow_add]; congr 1; omega
  have et : t^(2*m) = t^(2*(m-d)) * t^(2*d) := by rw [← pow_add]; congr 1; omega
  rw [e4, et, mul_pow, h2]
  have hz : (4^d * t^(2*d) : K) ≠ 0 := by positivity
  field_simp [hz]

/-- **Common estimate.** Multiplying each layer by `t^(2(m-d-s))` lets both
sums run free: the outside labels give the binomial theorem in `4/t^2` and
the exits give the square of the binomial theorem in `z/(2*t)`. -/
theorem special_bound (p m : ℕ) {z t : K} (hz : 0 ≤ z) (ht : 1 ≤ t) :
    specialSum z p m ≤ (2*t+z)^(2*m) * (1+4/t^2)^p := by
  have t0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have tn : t ≠ 0 := ne_of_gt t0
  have closed : (2*t+z)^(2*m) = (4^m * t^(2*m)) * ((1 + z/(2*t))^m)^2 := by
    rw [show (1 + z/(2*t)) = (2*t+z)/(2*t) from by field_simp, div_pow, div_pow,
      ← pow_mul' (2*t+z) 2 m, ← pow_mul' (2*t) 2 m, mul_pow, pow_mul (2:K) 2 m,
      show (2:K)^2 = 4 by norm_num]
    field_simp
  calc
    specialSum z p m ≤
        ∑ d ∈ range (m+1), ∑ s ∈ range (m+1-d),
          (4^m * t^(2*m)) * ((m.choose d : K) * (z/(2*t))^d)^2 *
            ((p.choose s : K) * (4/t^2)^s) := by
      unfold specialSum special
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro s hs
      have dm : d ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hd)
      have dsm : d + s ≤ m := by have := mem_range.mp hs; omega
      have h1 : (1:K) ≤ t^(2*(m-d-s)) := by
        simpa using pow_le_pow_left₀ (show (0:K) ≤ 1 by norm_num) ht (2*(m-d-s))
      have ht2 : (t^2)^s = t^(2*s) := (pow_mul t 2 s).symm
      calc
        (m.choose d : K)^2 * (p.choose s : K) * z^(2*d) * 4^(m+s-d) =
            (m.choose d : K)^2 * (p.choose s : K) * z^(2*d) * 4^(m+s-d) * 1 := (mul_one _).symm
        _ ≤ (m.choose d : K)^2 * (p.choose s : K) * z^(2*d) * 4^(m+s-d) * t^(2*(m-d-s)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (4^m * t^(2*m)) * ((m.choose d : K) * (z/(2*t))^d)^2 *
            ((p.choose s : K) * (4/t^2)^s) := by
          rw [show m+s-d = (m-d)+s by omega, pow_add (4:K) (m-d) s, div_pow (4:K) (t^2) s,
            ht2, ← exit_part (z := z) (t := t) (m := m) (d := d) tn dm,
            show 2*(m-d) = 2*(m-d-s) + 2*s by omega, pow_add t (2*(m-d-s)) (2*s)]
          have hz : (t^(2*s) : K) ≠ 0 := pow_ne_zero _ tn
          field_simp [hz]
    _ ≤ ((4^m * t^(2*m)) * (∑ d ∈ range (m+1), ((m.choose d : K) * (z/(2*t))^d)^2)) *
        (∑ s ∈ range (p+1), (p.choose s : K) * (4/t^2)^s) := by
      rw [Finset.mul_sum (range (m+1)) _ (4^m * t^(2*m)), Finset.sum_mul_sum]
      apply sum_le_sum
      intro d _
      rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_extend (g := fun j => (p.choose j : K) * (4/t^2)^j) (fun j => by positivity)
          (fun j hj => by simp [Nat.choose_eq_zero_of_lt hj])) (by positivity)
    _ ≤ ((4^m * t^(2*m)) * (∑ d ∈ range (m+1), (m.choose d : K) * (z/(2*t))^d)^2) *
        (∑ s ∈ range (p+1), (p.choose s : K) * (4/t^2)^s) := by
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun s _ => by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sq_sum_le fun d =>
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg hz (by positivity)) _)
    _ = (2*t+z)^(2*m) * (1+4/t^2)^p := by
      rw [choose_sum_pow m (z/(2*t)), choose_sum_pow p (4/t^2), closed]

end

/-- The zero table at 90% core: pre-overhead base `1.84` with `t = 6`. -/
theorem special_zero90 (hp : 9*m ≤ p) : specialSum (1:ℚ) p m ≤ (46/25)^(m+p) := by
  refine (special_bound p m (z := (1:ℚ)) (t := 6) (by norm_num) (by norm_num)).trans ?_
  rw [show ((2:ℚ)*6+1)^(2*m) = 169^m by rw [pow_mul]; norm_num,
    show (1 + 4/(6:ℚ)^2) = 10/9 by norm_num]
  exact proportion (p := p) (m := m) (M := 1) (P := 9) (by decide) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `z = 2` at 90% core: pre-overhead base `1.87` with `t = 6`. -/
theorem special_two90 (hp : 9*m ≤ p) : specialSum (2:ℚ) p m ≤ (187/100)^(m+p) := by
  refine (special_bound p m (z := (2:ℚ)) (t := 6) (by norm_num) (by norm_num)).trans ?_
  rw [show ((2:ℚ)*6+2)^(2*m) = 196^m by rw [pow_mul]; norm_num,
    show (1 + 4/(6:ℚ)^2) = 10/9 by norm_num]
  exact proportion (p := p) (m := m) (M := 1) (P := 9) (by decide) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Eight types at 90% core, one-sided with `a = 8` or rectangular with
`ab = 64`: pre-overhead base `1.992` with `t = 29/4`. -/
theorem special_eight90 (hp : 9*m ≤ p) : specialSum (8:ℚ) p m ≤ (249/125)^(m+p) := by
  refine (special_bound p m (z := (8:ℚ)) (t := 29/4) (by norm_num) (by norm_num)).trans ?_
  rw [show ((2:ℚ)*(29/4)+8)^(2*m) = (2025/4)^m by rw [pow_mul]; norm_num,
    show (1 + 4/((29/4:ℚ)^2)) = 905/841 by norm_num]
  exact proportion (p := p) (m := m) (M := 1) (P := 9) (by decide) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The rectangular table with `a` row and `b` column types has `z = √(ab)`.
Its layers are bounded through every nonnegative rational `z'` with
`ab ≤ z'^2`. -/
theorem special_rectangular (a b p m : ℕ) {z' : ℚ} (hz' : 0 ≤ z')
    (hz : ((a*b:ℚ)) ≤ z'^2) {t : ℚ} (ht : 1 ≤ t) :
    (specialSum (Real.sqrt (a*b)) p m : ℝ) ≤
      (((2*t+z')^(2*m) * (1+4/t^2)^p : ℚ) : ℝ) := by
  have hmono : specialSum (Real.sqrt (a*b)) p m ≤ specialSum ((z' : ℚ) : ℝ) p m := by
    apply specialSum_mono
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast hz
  refine hmono.trans ?_
  have bound := special_bound (K := ℝ) p m (z := ((z' : ℚ) : ℝ)) (t := ((t : ℚ) : ℝ))
    (by exact_mod_cast hz') (by exact_mod_cast ht)
  refine bound.trans_eq ?_
  push_cast
  ring

/-- The profile tables of a restricted optimization: nonnegative counts on
the `a × b` pairs of types with total at most `n`. -/
def Profiles (a b n : ℕ) : Type := {M : Fin a → Fin b → ℕ // ∑ i, ∑ j, M i j ≤ n}

namespace Profiles

/-- Every entry is at most the total. -/
lemma entry_le {a b n : ℕ} (M : Profiles a b n) (i : Fin a) (j : Fin b) : M.1 i j ≤ n := by
  have h1 : M.1 i j ≤ ∑ j', M.1 i j' :=
    single_le_sum (f := fun j' => M.1 i j') (fun j' _ => Nat.zero_le _) (mem_univ j)
  have h2 : ∑ j', M.1 i j' ≤ ∑ i', ∑ j', M.1 i' j' :=
    single_le_sum (f := fun i' => ∑ j', M.1 i' j')
      (fun i' _ => sum_nonneg fun j' _ => Nat.zero_le _) (mem_univ i)
  exact (h1.trans h2).trans M.2

/-- The entries as positions in `0, …, n`. -/
def embed (a b n : ℕ) (M : Profiles a b n) : Fin a → Fin b → Fin (n+1) :=
  fun i j => ⟨M.1 i j, Nat.lt_succ_of_le (entry_le M i j)⟩

lemma embed_injective (a b n : ℕ) : Function.Injective (embed a b n) := by
  intro x y h
  apply Subtype.ext
  funext i j
  simpa [embed] using congrFun (congrFun h i) j

end Profiles

instance {a b n : ℕ} : Finite (Profiles a b n) :=
  Finite.of_injective _ (Profiles.embed_injective a b n)

instance {a b n : ℕ} : Fintype (Profiles a b n) := Fintype.ofFinite _

/-- There are at most `(n+1)^(ab)` profile tables of shape `a × b`, hence
`(n+1)^(a^2)` for the one-sided table. -/
lemma profiles_card (a b n : ℕ) : Fintype.card (Profiles a b n) ≤ (n+1)^(a*b) := by
  calc
    Fintype.card (Profiles a b n) ≤ Fintype.card (Fin a → Fin b → Fin (n+1)) :=
      Fintype.card_le_of_injective _ (Profiles.embed_injective a b n)
    _ = (n+1)^(a*b) := by simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]; congr 1; ring

/-- The rectangular table through the half sum `(a+b)/2`, which is at least
`√(ab)`. -/
theorem special_rectangular_half (a b p m : ℕ) {t : ℚ} (ht : 1 ≤ t) :
    (specialSum (Real.sqrt (a*b)) p m : ℝ) ≤
      (((2*t+(a+b)/2)^(2*m) * (1+4/t^2)^p : ℚ) : ℝ) := by
  refine special_rectangular a b p m (by positivity) ?_ ht
  nlinarith [sq_nonneg ((a:ℚ) - b)]

end ATSPCore
