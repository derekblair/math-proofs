import HasseEdgeLaplace

/-! Test a minor starting at 2. At a point with the wrong difference
signs, check just that point for a zero and move on. A successful row
controls every later point, including the common threshold 21. -/
namespace HasseCounting.Stack.Minor
open Differences
set_option maxHeartbeats 1300000

private def window (f : ℕ → ℤ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n+1, a => f a :: window f n (a+1)

private def nextRow (xs : List ℤ) := List.zipWith (· - ·) xs.tail xs

private theorem next_window (f : ℕ → ℤ) (n a : ℕ) :
    nextRow (window f (n+1) a) = window (fun i => f (i+1) - f i) n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change (f (a+1) - f a) :: nextRow (window f (n+1) (a+1)) =
      (f (a+1) - f a) :: window (fun i => f (i+1) - f i) n (a+1)
    rw [ih]

private def agrees (s : ℤ) : ℕ → List ℤ → Bool
  | 0, _ => true
  | _+1, [] => false
  | n+1, x :: xs => decide (0 ≤ s*x) && agrees s n (nextRow (x :: xs))

private theorem agrees_spec (s : ℤ) (f : ℕ → ℤ) (n a : ℕ)
    (h : agrees s (n+1) (window f (n+1) a) = true) :
    ∀ j ≤ n, 0 ≤ s * difference j f a := by
  induction n generalizing f with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    subst j
    simpa [window, agrees, difference] using h
  | succ n ih =>
    change (decide (0 ≤ s * f a) &&
      agrees s (n+1) (nextRow (window f (n+1+1) a))) = true at h
    rw [Bool.and_eq_true, decide_eq_true_eq, next_window] at h
    intro j hj
    cases j with
    | zero => exact h.1
    | succ j => exact ih (fun i => f (i+1) - f i) h.2 j (by omega)

private def atPoint (n : ℕ) (f : ℕ → ℤ) (a : ℕ) :=
  decide (0 < f a * f a) && agrees (f a) (n+1) (window f (n+1) a)

private def scanRows (n : ℕ) (f : ℕ → ℤ) : ℕ → ℕ → Bool
  | 0, a => atPoint n f a
  | k+1, a => atPoint n f a || (decide (f a ≠ 0) && scanRows n f k (a+1))

private theorem find_row (n : ℕ) (f : ℕ → ℤ) (k a : ℕ)
    (ok : scanRows n f k a = true) :
    ∃ b, b ≤ a+k ∧ (∀ t, a ≤ t → t < b → f t ≠ 0) ∧ atPoint n f b = true := by
  induction k generalizing a with
  | zero => exact ⟨a, le_rfl, fun t ht h => (not_lt.mpr ht h).elim, ok⟩
  | succ k ih =>
    rw [scanRows, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with yes | ⟨ne, rest⟩
    · exact ⟨a, by omega, fun t ht h => (not_lt.mpr ht h).elim, yes⟩
    obtain ⟨b,hb,early,row⟩ := ih (a+1) rest
    refine ⟨b, by omega, fun t ht h => ?_, row⟩
    by_cases e : t = a
    · rwa [e]
    exact early t (by omega) h

def checkLargeCurve (n : ℕ) (A : ℕ → ℕ → ℕ → ℤ) :=
  scanRows n (fun t => largeDet n (A t)) 19 2

def GridCurve (n : ℕ) (A : ℕ → ℕ → ℕ → ℤ) : Prop :=
  (∀ t, 2 ≤ t → detCurve n A t ≠ 0) ∧ SignRow 21 n A

theorem checkLargeCurve_sound {n : ℕ} (lo : 3 ≤ n) (hi : n ≤ 6)
    (A : ℕ → ℕ → ℕ → ℤ) (ok : checkLargeCurve n A = true)
    (step : ∀ i j a, A (a+1) i j - A a i j = A 1 i j - A 0 i j) : GridCurve n A := by
  simp only [checkLargeCurve, largeDet_eq lo hi] at ok
  obtain ⟨b,hb,early,row⟩ := find_row n (detCurve n A) 19 2 ok
  rw [atPoint, Bool.and_eq_true, decide_eq_true_eq] at row
  have signed : SignRow b n A := ⟨row.1, agrees_spec _ _ _ _ row.2⟩
  refine ⟨fun t ht => ?_, (signed.propagate step hb).2⟩
  rcases lt_or_ge t b with h|h
  · exact early t ht h
  have p := signed.tail step h
  intro zero
  simp [zero] at p

end HasseCounting.Stack.Minor
