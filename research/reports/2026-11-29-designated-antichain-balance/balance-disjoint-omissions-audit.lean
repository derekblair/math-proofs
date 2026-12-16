import Mathlib

namespace BalanceDisjointOmissions

theorem triangleOrWeightedMargin (beta bias p : ℚ)
    (h : bias ≤ (1-beta)/3) (hp : p = (1-bias)/2) :
    1/3+beta/6 ≤ p := by linarith

theorem squareCutEquivalent (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b ≤ c*(a+b) ↔
      a^2*b^2 ≤ c^2*(a^2+b^2) ∨
        (a^2*b^2-c^2*(a^2+b^2))^2 ≤ 4*c^4*a^2*b^2 := by
  have hab : 0 ≤ a*b := mul_nonneg ha hb
  have hcb : 0 ≤ c*(a+b) := mul_nonneg hc (by linarith)
  have h1 : a*b ≤ c*(a+b) ↔ (a*b)^2 ≤ (c*(a+b))^2 := by
    exact (sq_le_sq₀ hab hcb).symm
  rw [h1]
  let A := a^2*b^2-c^2*(a^2+b^2)
  let B := 2*c^2*a*b
  have hb0 : 0 ≤ B := by dsimp [B]; positivity
  have h2 : ((a*b)^2 ≤ (c*(a+b))^2) ↔ A ≤ B := by
    dsimp [A,B]
    constructor <;> intro h <;> nlinarith
  rw [h2]
  have h3 : B^2 = 4*c^4*a^2*b^2 := by dsimp [B]; ring
  rw [← h3]
  change A ≤ B ↔ a^2*b^2 ≤ c^2*(a^2+b^2) ∨ A^2 ≤ B^2
  by_cases hA : 0 ≤ A
  · have hsq : A^2 ≤ B^2 ↔ A ≤ B := sq_le_sq₀ hA hb0
    rw [hsq]
    constructor
    · exact Or.inr
    · intro h
      rcases h with h | h
      · exact le_trans (by dsimp [A]; linarith : A ≤ 0) hb0
      · exact h
  · have hz : A ≤ 0 := le_of_lt (lt_of_not_ge hA)
    have hp : a^2*b^2 ≤ c^2*(a^2+b^2) := by dsimp [A] at hz; linarith
    exact ⟨fun _ => Or.inl hp, fun _ => hz.trans hb0⟩

end BalanceDisjointOmissions

#print axioms BalanceDisjointOmissions.triangleOrWeightedMargin
#print axioms BalanceDisjointOmissions.squareCutEquivalent
