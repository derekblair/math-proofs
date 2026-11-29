import Mathlib

namespace MinplusDagCore

theorem fixedShiftCounts (enterFactor entranceArrive exitFactor exceptional n d : ℕ)
    (h₁ : enterFactor + entranceArrive + exceptional = n)
    (h₂ : exitFactor + exceptional = n-d) :
    enterFactor + entranceArrive + exitFactor + 2*exceptional = n+(n-d) := by
  omega

theorem depthOneCoreEightyFive :
    ((14872/75 : ℚ)/(6/11 : ℚ)^2)^3 * (17/11 : ℚ)^17 < (384/100 : ℚ)^20 := by
  norm_num

theorem depthOneCoreNinetyFour :
    ((14872/75 : ℚ)/(6/41 : ℚ)^2)^3 * (47/41 : ℚ)^47 < (1967/1000 : ℚ)^50 := by
  norm_num

theorem depthOneTilt :
    (4:ℚ)^3*(1+3/10)^2*(1+1/(4*(3/10))) = 14872/75 := by
  norm_num

#print axioms fixedShiftCounts
#print axioms depthOneCoreEightyFive
#print axioms depthOneCoreNinetyFour
#print axioms depthOneTilt
end MinplusDagCore
