import Init.Omega

namespace Erdos151DegreeFive

theorem largeAnchor (degree keep n : Nat)
    (hdegree : degree ≤ 12) (hkeep : keep ≥ 6)
    (hsubset : keep ≤ degree) (hn : n ≥ 64) :
    n - (1 + degree - keep) ≥ 57 := by omega

theorem fiveAnchor (degree n : Nat)
    (hdegree : degree ≤ 11) (hsubset : 5 ≤ degree)
    (hn : n ≥ 64) : n - (1 + degree - 5) ≥ 57 := by omega

theorem crossingBound (ambient core inside lone outside : Nat)
    (hcover : ambient = inside + outside)
    (hcol : 12 ≤ inside + lone)
    (hcapacity : core + lone ≤ ambient) :
    outside + core + 12 ≤ 2 * ambient := by omega

theorem fiveWing (ambient core d outside : Nat)
    (hambient : ambient ≤ 12) (hcore : 8 ≤ core)
    (hc : 2 ≤ d) (hloss : 1 + d ≤ outside)
    (hcross : outside + core + 12 ≤ 2 * ambient) :
    ambient = 12 ∧ d ≤ 3 ∧ core ≤ 9 ∧ (d = 3 → core = 8) := by omega

theorem weightedMixed (l m h₄ h₅ : Nat)
    (hSeymour : 3 * (l + m + h₄ + h₅) ≤
      2 * l + 3 * m + 4 * h₄ + 5 * h₅)
    (hLinks : 3 * h₄ + 5 * h₅ ≤ 2 * l + 3 * m) :
    l ≤ h₄ + 2 * h₅ ∧ h₄ + h₅ ≤ 3 * m := by omega

theorem noMiddle (l h₄ h₅ : Nat)
    (hSeymour : l ≤ h₄ + 2 * h₅)
    (hLinks : 3 * h₄ + 5 * h₅ ≤ 2 * l) :
    l + h₄ + h₅ = 0 := by omega

#print axioms largeAnchor
#print axioms fiveAnchor
#print axioms crossingBound
#print axioms fiveWing
#print axioms weightedMixed
#print axioms noMiddle

end Erdos151DegreeFive
