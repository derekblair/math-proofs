import W170
import W171
import W172
namespace RefinedCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
def wb34 : List Witness := ws170++ws171++ws172
def qb34 : List (ℕ×ℕ×ℕ×ℕ) := [(36,27,15,5),(36,27,16,5),(36,27,17,5),(36,27,18,5),(38,29,1,5),(38,29,2,5),(38,29,3,5),(38,29,4,5),(38,29,5,5),(38,29,6,5),(38,29,7,5),(38,29,8,5),(38,29,9,5),(38,29,10,5),(38,29,11,5),(38,29,12,5),(38,29,13,5),(38,29,14,5),(38,29,15,5),(38,29,16,5),(38,29,17,5),(38,29,18,5),(38,29,19,5)]
theorem wb34Valid : wb34.all checkW=true := by
  simp only [wb34,List.all_append,ws170Pass,ws171Pass,ws172Pass,Bool.and_true]
theorem wb34Quad : wb34.map quad=qb34 := by decide +kernel
#print axioms wb34Quad
end RefinedCheck
