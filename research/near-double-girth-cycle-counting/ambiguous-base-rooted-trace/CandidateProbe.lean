import Mathlib.Data.List.Basic
import Init.Omega

namespace CandidateProbe

variable {V W : Type} [DecidableEq W]

def probe (truth : V → W) (v : V) (candidates : List (V → W)) : List (V → W) :=
  candidates.filter fun p => p v == truth v

theorem contains_truth {truth : V → W} (v : V) {candidates : List (V → W)}
    (h : truth ∈ candidates) : truth ∈ probe truth v candidates := by
  exact List.mem_filter.mpr ⟨h, by simp⟩

private theorem filter_short_of_excluded {α : Type} (f : α → Bool) (xs : List α)
    (a : α) (ha : a ∈ xs) (hn : f a = false) :
    (xs.filter f).length < xs.length := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with ht | ht
    · subst b
      simp only [List.filter_cons, hn, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le f bs)
    · have H := ih ht
      by_cases hb : f b = true
      · simpa [List.filter_cons, hb] using Nat.succ_lt_succ H
      · have hb' : f b = false := by cases h : f b <;> simp_all
        simp [List.filter_cons, hb', Nat.lt_succ_of_le (Nat.le_of_lt H)]

theorem strict_when_split (truth : V → W) (v : V) (candidates : List (V → W))
    (p q : V → W) (hp : p ∈ candidates) (hq : q ∈ candidates)
    (split : p v ≠ q v) :
    (probe truth v candidates).length < candidates.length := by
  by_cases H : p v = truth v
  · exact filter_short_of_excluded _ _ q hq (by
      simp only [beq_eq_false_iff_ne]
      intro E
      exact split (H.trans E.symm))
  · exact filter_short_of_excluded _ _ p hp (by simp [H])

/-- A verified probe state keeps the true vector, and probes may be
    chosen from genuine disagreements only. -/
inductive Reach (truth : V → W) (orig : List (V → W)) : Nat → List (V → W) → Prop where
  | start : Reach truth orig 0 orig
  | step {k : Nat} {xs : List (V → W)} (prev : Reach truth orig k xs)
      (v : V) (p q : V → W) (hp : p ∈ xs) (hq : q ∈ xs) (split : p v ≠ q v) :
      Reach truth orig (k+1) (probe truth v xs)

theorem exact_at_unanimity {truth : V → W} {orig : List (V → W)}
    (present : truth ∈ orig) {k : Nat} {xs : List (V → W)} (hr : Reach truth orig k xs) :
    truth ∈ xs ∧ k + xs.length ≤ orig.length := by
  induction hr with
  | start => exact ⟨present, by simp⟩
  | step prev v p q hp hq split ih =>
    refine ⟨contains_truth v ih.1, ?_⟩
    have h := strict_when_split truth v _ p q hp hq split
    omega

theorem chosen_is_exact {truth : V → W} {xs : List (V → W)}
    (h : truth ∈ xs) (p : V → W) (hp : p ∈ xs)
    (unanimous : ∀ p q, p ∈ xs → q ∈ xs → p = q) :
    p = truth := unanimous p truth hp h

#print axioms strict_when_split
#print axioms exact_at_unanimity
#print axioms chosen_is_exact
end CandidateProbe
