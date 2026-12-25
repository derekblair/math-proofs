import W000
import W001
import W002
import W003
import W004
namespace RefinedCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
def wb00 : List Witness := ws000++ws001++ws002++ws003++ws004
def qb00 : List (ℕ×ℕ×ℕ×ℕ) := [(4,4,1,1),(6,6,1,1),(6,6,2,1),(6,6,1,2),(7,6,1,1),(7,6,2,1),(7,6,3,1),(7,6,1,2),(7,6,2,2),(7,6,1,3),(8,3,1,3),(8,3,2,3),(8,3,1,4),(8,6,1,2),(8,6,2,2),(8,6,3,2),(8,6,1,3),(8,6,2,3),(8,6,1,4),(8,7,1,1),(8,7,2,1),(8,7,3,1),(8,7,4,1),(8,7,1,2),(8,7,2,2),(8,7,3,2),(9,2,1,3),(9,2,2,3),(9,2,3,3),(9,2,1,4),(9,2,2,4),(9,2,1,5),(9,4,1,4),(9,4,2,4),(9,6,1,2),(9,6,2,2),(9,6,3,2),(9,6,4,2),(9,6,1,3),(9,6,2,3),(9,6,3,3),(9,6,1,4),(9,6,2,4),(9,6,1,5),(9,8,1,1),(9,8,2,1),(9,8,3,1),(9,8,4,1),(9,8,1,2),(9,8,2,2)]
theorem wb00Valid : wb00.all checkW=true := by
  simp only [wb00,List.all_append,ws000Pass,ws001Pass,ws002Pass,ws003Pass,ws004Pass,Bool.and_true]
theorem wb00Quad : wb00.map quad=qb00 := by decide +kernel
#print axioms wb00Quad
end RefinedCheck
