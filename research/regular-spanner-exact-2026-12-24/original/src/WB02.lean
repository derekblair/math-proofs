import W010
import W011
import W012
import W013
import W014
namespace RefinedCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
def wb02 : List Witness := ws010++ws011++ws012++ws013++ws014
def qb02 : List (ℕ×ℕ×ℕ×ℕ) := [(10,8,1,3),(10,8,2,3),(10,8,3,3),(10,8,1,4),(10,8,2,4),(10,9,1,1),(10,9,2,1),(10,9,3,1),(10,9,4,1),(10,9,1,2),(10,9,2,2),(10,9,3,2),(11,4,1,4),(11,4,2,4),(11,4,3,4),(11,6,1,5),(11,6,2,5),(11,6,3,5),(11,6,1,7),(11,8,1,2),(11,8,2,2),(11,8,3,2),(11,8,4,2),(11,8,5,2),(11,8,1,3),(11,8,2,3),(11,8,3,3),(11,8,4,3),(11,8,1,4),(11,8,2,4),(11,8,3,4),(11,10,1,1),(11,10,2,1),(11,10,3,1),(11,10,4,1),(11,10,5,1),(11,10,1,2),(11,10,2,2),(11,10,3,2),(11,10,4,2),(11,10,1,3),(11,10,2,3),(11,10,3,3),(12,7,1,6),(12,7,2,6),(12,7,3,6),(12,7,1,7),(12,7,2,7),(12,7,1,8),(12,8,1,3)]
theorem wb02Valid : wb02.all checkW=true := by
  simp only [wb02,List.all_append,ws010Pass,ws011Pass,ws012Pass,ws013Pass,ws014Pass,Bool.and_true]
theorem wb02Quad : wb02.map quad=qb02 := by decide +kernel
#print axioms wb02Quad
end RefinedCheck
