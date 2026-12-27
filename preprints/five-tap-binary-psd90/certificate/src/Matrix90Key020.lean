import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk020 : List (Fin 1291) := [200, 201, 202, 203, 204, 205, 206, 207, 208, 209]
theorem keyChunk020_pass : keyChunk020.all keyCheck=true := by decide
#print axioms keyChunk020_pass
end Stencil90
