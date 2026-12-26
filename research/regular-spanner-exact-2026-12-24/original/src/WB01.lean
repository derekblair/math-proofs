import W005
import W006
import W007
import W008
import W009
namespace RefinedCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
def wb01 : List Witness := ws005++ws006++ws007++ws008++ws009
def qb01 : List (ℕ×ℕ×ℕ×ℕ) := [(9,8,3,2),(9,8,1,3),(9,8,2,3),(9,8,1,4),(10,2,1,4),(10,2,2,4),(10,2,3,4),(10,2,1,5),(10,2,2,5),(10,2,1,6),(10,3,1,4),(10,3,2,4),(10,3,3,4),(10,3,1,5),(10,3,2,5),(10,4,1,4),(10,4,2,4),(10,4,3,4),(10,5,1,4),(10,5,2,4),(10,5,3,4),(10,6,1,3),(10,6,2,3),(10,6,3,3),(10,6,4,3),(10,6,1,4),(10,6,2,4),(10,6,3,4),(10,6,1,5),(10,6,2,5),(10,6,1,6),(10,7,1,2),(10,7,2,2),(10,7,3,2),(10,7,4,2),(10,7,5,2),(10,7,1,3),(10,7,2,3),(10,7,3,3),(10,7,4,3),(10,7,1,4),(10,7,2,4),(10,7,3,4),(10,7,1,5),(10,7,2,5),(10,7,1,6),(10,8,1,2),(10,8,2,2),(10,8,3,2),(10,8,4,2)]
theorem wb01Valid : wb01.all checkW=true := by
  simp only [wb01,List.all_append,ws005Pass,ws006Pass,ws007Pass,ws008Pass,ws009Pass,Bool.and_true]
theorem wb01Quad : wb01.map quad=qb01 := by decide +kernel
#print axioms wb01Quad
end RefinedCheck
