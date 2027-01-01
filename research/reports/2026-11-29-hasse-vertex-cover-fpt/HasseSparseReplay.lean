import HasseConvolutionReplay

/-! At the unperturbed matrix a whole subtree is absent whenever a
slot forbids a type. Count with natural numbers and recurse only on
permitted letters. This is an observer, with no time bound required. -/
namespace HasseCounting.ConvolutionReplay
open CoMoMCoefficientGrowth

section
variable {K J : Type} [DecidableEq J] [Fintype J]

def words (allowed : K → J → Bool) : ℕ → List K → (J → ℕ) → ℕ
  | _, [], N => if ∀ j, N j = 0 then 1 else 0
  | 0, _ :: _, _ => 0
  | f+1, i :: l, N =>
    words allowed f l N + ∑ j, if allowed i j = true ∧ 0 < N j then
      words allowed f (i :: l) (GapWords.decrement N j) else 0

theorem words_cast (a : K → J → Bool) (f : ℕ) (l : List K) (N : J → ℕ) :
    (words a f l N : ℚ) = coeff (matrix a) f l N := by
  induction f generalizing l N with
  | zero =>
    cases l with
    | nil => by_cases h : ∀ j, N j = 0 <;> simp [words, coeff, h]
    | cons => simp [words, coeff]
  | succ f ih =>
    cases l with
    | nil => by_cases h : ∀ j, N j = 0 <;> simp [words, coeff, h]
    | cons i l =>
      rw [words, coeff, Nat.cast_add, Nat.cast_sum, ih]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases e : a i j = true
      · by_cases h : 0 < N j
        · simp [matrix, GapWordCoefficients.row, e, h, ih]
        · simp [matrix, GapWordCoefficients.row, e, h]
      · simp [matrix, GapWordCoefficients.row, e]

end

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V] [DecidableLT V]

def sparseValue (c : List V) : ℕ :=
  words (Exec.accept c) (HasseFixedCoreCount.bound c + Fintype.card V)
    (List.finRange (HasseFixedCoreCount.bound c)) (Exec.tally c)

/-- The same value as interpolation at zero, without enumerating
the positive nodes or materializing their perturbed matrices. -/
theorem sparseValue_eq (c : List V) : (sparseValue c : ℚ) = orderValue c := by
  let N := census (Exec.kind c)
  have tall : Exec.tally c = ⇑N := funext fun j => (census_apply _ _).symm
  have all : copies (List.finRange (HasseFixedCoreCount.bound c)) = fun _ => 1 := by
    funext i
    simp [copies]
  unfold sparseValue orderValue
  rw [words_cast, tall, ← census_mass (Exec.kind c), recover_eq,
    coeff_exact (matrix (Exec.accept c)) (HasseFixedCoreCount.bound c + populationDegree N)
      (List.finRange (HasseFixedCoreCount.bound c)) N (List.nodup_finRange _) (by simp), all]

theorem sparseValue_num (c : List V) : (orderValue c).num = (sparseValue c : ℤ) := by
  rw [← sparseValue_eq, Rat.num_natCast]

end HasseCounting.ConvolutionReplay
