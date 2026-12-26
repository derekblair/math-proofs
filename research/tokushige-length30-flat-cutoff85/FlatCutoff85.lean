import Std

namespace TokushigeLength30

/-- Both flat difference margins force the two shifted bucket histograms.
This checks the integer identity used by the exact roster, not the roster. -/
theorem flatBuckets_rotate (a b c : Fin 3 → Nat)
    (ha : a 0 + a 1 + a 2 = 10)
    (hb : b 0 + b 1 + b 2 = 10)
    (h0 : a 0 + b 0 + c 0 = 10)
    (h1 : a 1 + b 1 + c 1 = 10)
    (h2 : a 2 + b 2 + c 2 = 10)
    (g0 : a 0 + b 1 + c 2 = 10)
    (g1 : a 1 + b 2 + c 0 = 10)
    (_g2 : a 2 + b 0 + c 1 = 10) :
    (b 0 = a 1 ∧ b 1 = a 2 ∧ b 2 = a 0) ∧
    (c 0 = a 2 ∧ c 1 = a 0 ∧ c 2 = a 1) := by
  repeat' constructor <;> omega

/-- Conditional on three slice-length bounds, the admissible word length
is at most 85. This does not establish the slice bounds themselves. -/
theorem cutoff85 (p q r k : Nat)
    (hp : p ≤ 29) (hq : q ≤ 29) (hr : r ≤ 29)
    (hlen : p + q + r = 3 * k + 1) : p + q + r ≤ 85 := by
  omega

#print axioms flatBuckets_rotate
#print axioms cutoff85
end TokushigeLength30
