import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk023 : List (Fin 1291) := [230, 231, 232, 233, 234, 235, 236, 237, 238, 239]
theorem keyChunk023_pass : keyChunk023.all keyCheck=true := by decide
#print axioms keyChunk023_pass
end Stencil90
