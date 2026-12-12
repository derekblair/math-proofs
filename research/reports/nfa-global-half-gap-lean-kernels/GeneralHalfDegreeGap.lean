import ProductiveTrim
import HalfDegreeGap

namespace NfaHalfDegreeGap
open ProductiveTrim GlobalGapWords

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [Fintype A]

/-- Exact-length half-degree gap for arbitrary ordinary NFAs with a global
polynomial acceptance-count bound. Nonproductive vertices are removed
without changing the count on any word. -/
theorem arbitrary
    (δ : A → Matrix Q Q ℕ) (hBool : ∀ a s t, δ a s t≤1)
    (I F : Finset Q) (d C : ℕ)
    (hglobal : ∀ w, score δ I F w ≤ C*(w.length+1)^(d+1)) :
    ∃ p H budget : ℕ, 0<p ∧ 0<budget ∧ ∀ residue : ℕ,
      (∀ w : List A, H≤w.length → w.length ≡ residue [MOD p] →
        0<score δ I F w → w.length^(d+1) ≤ score δ I F w * budget) ∨
      (∃ N : ℕ, ∃ B : ℝ, 0≤B ∧ ∀ n : ℕ, N≤n → n ≡ residue [MOD p] →
        ∃ v : List A, v.length=n ∧ 0<score δ I F v ∧
          (score δ I F v : ℝ) ≤ B*(n:ℝ)^d*Real.sqrt n) := by
  have hd := trimmed (trim δ I F) (bool_trim δ I F hBool) (liftSet I) (liftSet F)
    d C (fun w => (score_trim_eq δ I F w).trans_le (hglobal w))
    (core_access δ I F) (core_exit δ I F)
  simpa only [score_trim_eq] using hd

#print axioms arbitrary
end NfaHalfDegreeGap
