import Mathproofs.Combinatorics.HammingBurningExact25
import Mathproofs.Combinatorics.TernarySmallResidual5

/-!
# Tokushige's simultaneous-band problem: faithful statement and reductions

N. Tokushige, *Alon's transmitting problem and multicolor Beck–Spencer Lemma*,
arXiv:2406.19945v3, §3.2, works in `𝔽₃ⁿ` with `n = 3k+1`. He puts
`f(u,v) = |2n/3 - d(u,v)|` and `g(u,v) = max {f(u,v), f(u,v'), f(u,v'')}`, where `v'` and
`v''` add `1` and `2` to every coordinate of `v`. He asks whether for all
`u₁, …, uₙ ∈ 𝔽₃ⁿ` there is `w ∈ 𝔽₃ⁿ` with `g(uᵢ, w) < i` for every `1 ≤ i ≤ n`.
The pull request calls this "Problem 12".

This file states the problem in exactly that form (`Statement k`), with `3·f` and `3·g`
so that everything is a natural number. It then proves:

* `g3_lt_iff`: `g(u,w) < i` holds exactly when the three symbol counts of `w - u` lie in
  the band `[k+1-i, k+i]`. This is the band form used by `OneCenterBudget`.
* `statement_le5`: the statement holds for every `k ≤ 5`.
* `burningNumber_of_statement`: `Statement k → b(H(3k+1,3)) = 2k+2`, for `k ≥ 1`.
* the burning numbers `b(H(3k+1,3)) = 2k+2` for `1 ≤ k ≤ 5`;
* the upper halves `HasHammingBurningCover n b` of the six burning numbers that
  PR #296 claims for `n = 15, 18, 20, 21, 23, 24`.

`Statement 7`, `Statement 8`, `Statement 9` and the six lower halves are recorded here
as statements (`ProblemCases789`, `SixBurningNumbers`) and are **not** proved in this file.
`TernaryFourBallBurning` proves the lower halves for `n = 20` and `n = 23`. It also
reduces `SixBurningNumbers` to the four remaining lower bounds (`sixBurningNumbers_iff`).
-/

namespace TokushigeProblem
open TernaryCover TernaryContingency

/-! ## The statement -/

/-- `addDigit x t` is `x + t` in `ℤ/3`, reading `a, b, c` as `0, 1, 2`. -/
def addDigit : Digit → Digit → Digit
  | x, .a => x
  | .a, .b => .b
  | .b, .b => .c
  | .c, .b => .a
  | .a, .c => .c
  | .b, .c => .a
  | .c, .c => .b

theorem addDigit_code (x t : Digit) :
    symCode (addDigit x t) = (symCode x + symCode t) % 3 := by
  cases x <;> cases t <;> rfl

/-- `negDigit t` is `-t` in `ℤ/3`. -/
def negDigit : Digit → Digit
  | .a => .a
  | .b => .c
  | .c => .b

/-- The word `v + t·𝟏`: the constant `t` is added to every coordinate of `v`. -/
def shiftWord (t : Digit) (v : List Digit) : List Digit :=
  v.map (fun x => addDigit x t)

/-- Tokushige's `f(u,v) = |2n/3 - d(u,v)|`, multiplied by `3`:
`f3 n u v = 3·f(u,v) = |2n - 3·d(u,v)|`, where `d` is the Hamming distance. -/
def f3 (n : Nat) (u v : List Digit) : Nat :=
  Int.natAbs (2 * (n : Int) - 3 * (hamming u v : Int))

/-- Tokushige's `g(u,v) = max {f(u,v), f(u,v'), f(u,v'')}` with `v' = v + 𝟏` and
`v'' = v + 2·𝟏`, multiplied by `3`. -/
def g3 (n : Nat) (u v : List Digit) : Nat :=
  max (f3 n u v) (max (f3 n u (shiftWord .b v)) (f3 n u (shiftWord .c v)))

/-- **Tokushige's problem for `n = 3k+1`.** For all `u₁, …, uₙ ∈ 𝔽₃ⁿ` there is
`w ∈ 𝔽₃ⁿ` with `g(uᵢ, w) < i` for all `1 ≤ i ≤ n`. The centre `u ⟨j, _⟩` is Tokushige's
`u_{j+1}`, and `g(u,w) < j+1` is written `3·g(u,w) < 3·(j+1)`. -/
def Statement (k : Nat) : Prop :=
  ∀ u : Fin (3*k+1) → List Digit, (∀ j, (u j).length = 3*k+1) →
    ∃ w : List Digit, w.length = 3*k+1 ∧
      ∀ j : Fin (3*k+1), g3 (3*k+1) (u j) w < 3 * (j.val + 1)

/-- `b(H(n,3)) = b`: a burning sequence of length `b` exists and no shorter one does. -/
def BurningNumberIs (n b : Nat) : Prop :=
  HasHammingBurningCover n b ∧ ∀ l < b, ¬ HasHammingBurningCover n l

/-- The three cases of Tokushige's problem claimed by PR #296 (a statement, not proved
here). -/
def ProblemCases789 : Prop := Statement 7 ∧ Statement 8 ∧ Statement 9

/-- The six burning numbers claimed by PR #296 besides `n = 12, 25` (a statement, not
proved here). -/
def SixBurningNumbers : Prop :=
  BurningNumberIs 15 12 ∧ BurningNumberIs 18 14 ∧ BurningNumberIs 20 15 ∧
    BurningNumberIs 21 16 ∧ BurningNumberIs 23 17 ∧ BurningNumberIs 24 18

/-! ## Distances to translates and symbol counts of the difference word -/

theorem addDigit_a (x : Digit) : addDigit x .a = x := by
  cases x <;> rfl

theorem shiftWord_a (v : List Digit) : shiftWord .a v = v := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    show addDigit x .a :: shiftWord .a xs = x :: xs
    rw [addDigit_a, ih]

theorem shiftWord_length (t : Digit) (v : List Digit) :
    (shiftWord t v).length = v.length := by
  simp [shiftWord]

/-- One coordinate: `u_j ≠ w_j + t` exactly when `w_j - u_j ≠ -t`. -/
theorem bit_shift_diff (x y t : Digit) :
    bit (decide (x ≠ addDigit y t)) + bit (decide (diff x y = negDigit t)) = 1 := by
  cases x <;> cases y <;> cases t <;> decide

/-- `d(u, w + t·𝟏) + c_{-t}(w - u) = n`. -/
theorem hamming_shift_add_tally (t : Digit) :
    ∀ (u w : List Digit), u.length = w.length →
      hamming u (shiftWord t w) + tally (negDigit t) (differenceWord u w) = u.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have ih := hamming_shift_add_tally t xs ys (by simpa using h)
    have hc := bit_shift_diff x y t
    have e1 : hamming (x :: xs) (shiftWord t (y :: ys)) =
        bit (decide (x ≠ addDigit y t)) + hamming xs (shiftWord t ys) := rfl
    have e2 : tally (negDigit t) (differenceWord (x :: xs) (y :: ys)) =
        bit (decide (diff x y = negDigit t)) + tally (negDigit t) (differenceWord xs ys) := rfl
    rw [e1, e2, List.length_cons]
    omega

theorem tally_sum (w : List Digit) : tally .a w + tally .b w + tally .c w = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have e (d : Digit) : tally d (x :: xs) = bit (decide (x = d)) + tally d xs := rfl
    rw [e, e, e, List.length_cons]
    cases x <;> simp [bit] <;> omega

/-- The arithmetic core: for a count `c` and a distance `d = n - c` with `n = 3k+1`,
`|2n - 3d| < 3i` exactly when `k+1 ≤ c+i` and `c ≤ k+i`. -/
theorem natAbs_lt_iff_band (k i c d : Nat) (h : d + c = 3*k+1) :
    Int.natAbs (2 * ((3*k+1 : Nat) : Int) - 3 * (d : Int)) < 3 * i ↔
      (k + 1 ≤ c + i ∧ c ≤ k + i) := by
  have hab := Int.natAbs_eq (2 * ((3*k+1 : Nat) : Int) - 3 * (d : Int))
  constructor
  · intro hlt
    rcases hab with e | e <;> omega
  · intro hb
    rcases hab with e | e <;> omega

/-- **Tokushige's condition is the band condition.** For words of length `n = 3k+1`,
`g(u,w) < i` holds exactly when every symbol count of `w - u` lies in `[k+1-i, k+i]`. -/
theorem g3_lt_iff (k i : Nat) (u w : List Digit)
    (hu : u.length = 3*k+1) (hw : w.length = 3*k+1) :
    g3 (3*k+1) u w < 3 * i ↔
      OneCenterBudget.good k i (wordCounts (differenceWord u w)) = true := by
  have hl : u.length = w.length := hu.trans hw.symm
  have ea := hamming_shift_add_tally .a u w hl
  have eb := hamming_shift_add_tally .b u w hl
  have ec := hamming_shift_add_tally .c u w hl
  rw [shiftWord_a] at ea
  rw [hu] at ea eb ec
  simp only [negDigit] at ea eb ec
  have ha := natAbs_lt_iff_band k i _ _ ea
  have hb := natAbs_lt_iff_band k i _ _ ec
  have hc := natAbs_lt_iff_band k i _ _ eb
  unfold g3 f3 OneCenterBudget.good OneCenterBudget.goodColor wordCounts
  simp only [Nat.max_lt, Bool.and_eq_true, decide_eq_true_eq]
  rw [ha, hb, hc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h3⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨h1, h2, h3⟩

/-! ## The statement for `k ≤ 5` -/

/-- The band form for all centre sequences (as in `OneCenterBudget.small_residual_le5`)
implies Tokushige's statement. -/
theorem statement_of_band_form (k : Nat)
    (h : ∀ centers : Nat → Word, (∀ i, (centers i).length = 3*k+1) →
      ∃ w : Word, w.length = 3*k+1 ∧
        ∀ i, 1 ≤ i → OneCenterBudget.good k i (wordCounts (differenceWord (centers i) w)) = true) :
    Statement k := by
  intro u hu
  let centers : Nat → Word := fun j =>
    if hj : 1 ≤ j ∧ j ≤ 3*k+1 then u ⟨j - 1, by omega⟩ else List.replicate (3*k+1) .a
  have hl : ∀ j, (centers j).length = 3*k+1 := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ 3*k+1
    · simp only [centers, hj]
      exact hu _
    · simp only [centers, hj, ↓reduceDIte, List.length_replicate]
  obtain ⟨w, hw, hg⟩ := h centers hl
  refine ⟨w, hw, fun j => ?_⟩
  have hgj := hg (j.val + 1) (by omega)
  have hc : centers (j.val + 1) = u j := by
    have hj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ 3*k+1 := ⟨by omega, j.isLt⟩
    simp only [centers, hj, and_self, ↓reduceDIte]
    exact congrArg u (Fin.ext (show j.val + 1 - 1 = j.val by omega))
  rw [hc] at hgj
  exact (g3_lt_iff k (j.val + 1) (u j) w (hu j) hw).2 hgj

/-- **Tokushige's problem holds for every `k ≤ 5`.** -/
theorem statement_le5 (k : Nat) (hk : k ≤ 5) : Statement k :=
  statement_of_band_form k (OneCenterBudget.small_residual_le5 k hk)

/-! ## From the statement to the burning number -/

/-- The three constant words give a burning sequence of length `⌊2n/3⌋ + 2`
(Tokushige's upper bound for `q = 3`). -/
theorem upper_cover (n : Nat) (hn : 2 ≤ n) : HasHammingBurningCover n ((2*n)/3 + 2) := by
  let c : Fin ((2*n)/3 + 2) → List Digit := fun i =>
    List.replicate n (if i.val = 0 then .a else if i.val = 1 then .b else .c)
  refine ⟨c, ?_, ?_⟩
  · intro i
    simp [c]
  · intro w hw
    have hl := member_word_length hw
    have h := three_constants_upper w (by omega)
    simp only [hl] at h
    have h3 : 3 ≤ (2*n)/3 + 2 := by omega
    rcases h with h | h | h
    · exact ⟨⟨0, by omega⟩, by simpa [c] using h⟩
    · exact ⟨⟨1, by omega⟩, by simpa [c] using h⟩
    · exact ⟨⟨2, by omega⟩, by simpa [c] using h⟩

/-- If `g(u,w) < j+1`, every translate `w + t·𝟏` is at distance more than `2k - (j+1)`
from `u` (for words of length `3k+1`), i.e. `2k < d(u, w+t·𝟏) + (j+1)`. -/
theorem far_of_g3 (k j : Nat) (u w : List Digit) (t : Digit)
    (h : g3 (3*k+1) u w < 3 * (j + 1)) :
    2*k < hamming u (shiftWord t w) + (j+1) := by
  have hf : f3 (3*k+1) u (shiftWord t w) < 3 * (j + 1) := by
    unfold g3 at h
    cases t with
    | a => rw [shiftWord_a]; omega
    | b => omega
    | c => omega
  unfold f3 at hf
  have hab := Int.natAbs_eq (2 * ((3*k+1 : Nat) : Int) - 3 * (hamming u (shiftWord t w) : Int))
  rcases hab with e | e <;> omega

/-- **Tokushige's reduction.** If the statement holds for `k`, there is no burning sequence
of length `2k+1` in `H(3k+1, 3)`. Feed the centres `v₂, …, v_{2k+1}` to the statement
as `u₁, …, u_{2k}`. Every translate of the resulting `w` then escapes them, and one
translate also escapes `v₁`. -/
theorem no_cover_of_statement (k : Nat) (h : Statement k) :
    ¬ HasHammingBurningCover (3*k+1) (2*k+1) := by
  rintro ⟨c, hc, cover⟩
  let u : Fin (3*k+1) → List Digit := fun j =>
    if hj : j.val + 1 < 2*k+1 then c ⟨j.val + 1, hj⟩ else List.replicate (3*k+1) .a
  have hu : ∀ j, (u j).length = 3*k+1 := by
    intro j
    by_cases hj : j.val + 1 < 2*k+1
    · simp only [u, hj, ↓reduceDIte]
      exact hc _
    · simp only [u, hj, ↓reduceDIte, List.length_replicate]
  obtain ⟨w, hw, hg⟩ := h u hu
  have h0 : 0 < 2*k+1 := by omega
  have hc0 : (c ⟨0, h0⟩).length = 3*k+1 := hc _
  have hsum := tally_sum (differenceWord (c ⟨0, h0⟩) w)
  rw [OneCenterBudget.differences_length _ w (hc0.trans hw.symm), hc0] at hsum
  -- choose a translate escaping the first (largest) ball
  obtain ⟨t, ht⟩ : ∃ t : Digit, tally (negDigit t) (differenceWord (c ⟨0, h0⟩) w) ≤ k := by
    by_cases h1 : tally .a (differenceWord (c ⟨0, h0⟩) w) ≤ k
    · exact ⟨.a, h1⟩
    · by_cases h2 : tally .c (differenceWord (c ⟨0, h0⟩) w) ≤ k
      · exact ⟨.b, h2⟩
      · exact ⟨.c, by show tally .b (differenceWord (c ⟨0, h0⟩) w) ≤ k; omega⟩
  have hmem : shiftWord t w ∈ words (3*k+1) :=
    (mem_words_iff_length _ _).2 ((shiftWord_length t w).trans hw)
  obtain ⟨i, hi⟩ := cover _ hmem
  by_cases i0 : i.val = 0
  · have he : c i = c ⟨0, h0⟩ := congrArg c (Fin.ext i0)
    rw [he] at hi
    have e := hamming_shift_add_tally t (c ⟨0, h0⟩) w (hc0.trans hw.symm)
    rw [hc0] at e
    omega
  · have hil := i.isLt
    have hj : i.val - 1 + 1 < 2*k+1 := by omega
    have hj' : i.val - 1 < 3*k+1 := by omega
    have hui : u ⟨i.val - 1, hj'⟩ = c i := by
      simp only [u, hj, ↓reduceDIte]
      exact congrArg c (Fin.ext (show i.val - 1 + 1 = i.val by omega))
    have hgi := hg ⟨i.val - 1, hj'⟩
    rw [hui] at hgi
    have hf := far_of_g3 k (i.val - 1) (c i) w t hgi
    omega

/-- **If Tokushige's statement holds for `k ≥ 1`, then `b(H(3k+1,3)) = 2k+2`.** -/
theorem burningNumber_of_statement (k : Nat) (hk : 1 ≤ k) (h : Statement k) :
    BurningNumberIs (3*k+1) (2*k+2) := by
  refine ⟨?_, fun l hl hcov =>
    no_cover_of_statement k h (hammingBurning_mono _ _ _ (by omega) hcov)⟩
  have hup := upper_cover (3*k+1) (by omega)
  have e : (2*(3*k+1))/3 + 2 = 2*k+2 := by omega
  rwa [e] at hup

/-! ## Consequences -/

/-- `b(H(4,3)) = 4`. -/
theorem burningNumber_4 : BurningNumberIs 4 4 :=
  burningNumber_of_statement 1 (by decide) (statement_le5 1 (by decide))

/-- `b(H(7,3)) = 6`. -/
theorem burningNumber_7 : BurningNumberIs 7 6 :=
  burningNumber_of_statement 2 (by decide) (statement_le5 2 (by decide))

/-- `b(H(10,3)) = 8`. -/
theorem burningNumber_10 : BurningNumberIs 10 8 :=
  burningNumber_of_statement 3 (by decide) (statement_le5 3 (by decide))

/-- `b(H(13,3)) = 10`. -/
theorem burningNumber_13 : BurningNumberIs 13 10 :=
  burningNumber_of_statement 4 (by decide) (statement_le5 4 (by decide))

/-- `b(H(16,3)) = 12`. -/
theorem burningNumber_16 : BurningNumberIs 16 12 :=
  burningNumber_of_statement 5 (by decide) (statement_le5 5 (by decide))

/-- `b(H(12,3)) = 10`, restated. -/
theorem burningNumber_12 : BurningNumberIs 12 10 :=
  ternaryHamming12_burningNumber_ten

/-- `b(H(25,3)) = 18`, restated. -/
theorem burningNumber_25 : BurningNumberIs 25 18 :=
  ternaryHamming25_burningNumber_eighteen

/-- Conditional: Tokushige's statement for `k = 7` gives `b(H(22,3)) = 16`. -/
theorem burningNumber_22_of_statement7 (h : Statement 7) : BurningNumberIs 22 16 :=
  burningNumber_of_statement 7 (by decide) h

/-- Conditional: Tokushige's statement for `k = 9` gives `b(H(28,3)) = 20`. -/
theorem burningNumber_28_of_statement9 (h : Statement 9) : BurningNumberIs 28 20 :=
  burningNumber_of_statement 9 (by decide) h

/-- The upper halves of the six claimed burning numbers: the constant-word burning
sequences of lengths `12, 14, 15, 16, 17, 18` in dimensions `15, 18, 20, 21, 23, 24`. -/
theorem six_upper_covers :
    HasHammingBurningCover 15 12 ∧ HasHammingBurningCover 18 14 ∧
      HasHammingBurningCover 20 15 ∧ HasHammingBurningCover 21 16 ∧
      HasHammingBurningCover 23 17 ∧ HasHammingBurningCover 24 18 :=
  ⟨upper_cover 15 (by decide), upper_cover 18 (by decide), upper_cover 20 (by decide),
    upper_cover 21 (by decide), upper_cover 23 (by decide), upper_cover 24 (by decide)⟩

end TokushigeProblem

#print axioms TokushigeProblem.g3_lt_iff
#print axioms TokushigeProblem.statement_le5
#print axioms TokushigeProblem.no_cover_of_statement
#print axioms TokushigeProblem.burningNumber_of_statement
#print axioms TokushigeProblem.burningNumber_13
#print axioms TokushigeProblem.burningNumber_16
#print axioms TokushigeProblem.burningNumber_22_of_statement7
#print axioms TokushigeProblem.burningNumber_28_of_statement9
#print axioms TokushigeProblem.six_upper_covers
